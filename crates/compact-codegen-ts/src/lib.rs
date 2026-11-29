// This file is part of Compact.
// Copyright (C) 2025 Midnight Foundation
// SPDX-License-Identifier: Apache-2.0
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

mod mir;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use compact_hir::{
    Circuit, CurveFieldKind, CurveKind, EnumDecl, LedgerAdt, NewTypeDecl, Program as HirProgram,
    StructDecl, Type,
};
use compact_span::Span as CompactSpan;
use oxc_allocator::{Allocator, ArenaVec, GetAllocator};
use oxc_ast::ast::*;
use oxc_ast::builder::{AstBuilder, GetAstBuilder};
use oxc_codegen::{Codegen, CodegenOptions};
use oxc_isolated_declarations::{IsolatedDeclarations, IsolatedDeclarationsOptions};
use oxc_semantic::SemanticBuilder;
use oxc_span::{SPAN, SourceType, Span};
use oxc_str::{Ident, Str};
use oxc_syntax::number::NumberBase;
use oxc_syntax::operator::{AssignmentOperator, BinaryOperator};
use oxc_transformer::{TransformOptions, Transformer};
use thiserror::Error;

#[derive(Debug, Error)]
pub enum TsCodegenError {
    #[error("oxc isolated declarations failed:\n{}", .0.join("\n"))]
    IsolatedDeclarations(Vec<String>),
    #[error("oxc transformer failed:\n{}", .0.join("\n"))]
    Transform(Vec<String>),
}

pub struct TsCodegenInput<'a> {
    pub program: &'a HirProgram,
    pub source_name: &'a str,
    pub source_text: &'a str,
    /// Map of exported proof circuit name -> lowercase hex SHA-256 of its verifier key.
    pub verifier_key_hashes: &'a BTreeMap<String, String>,
    /// Lowered MIR circuits for all exported circuits, pure circuits, and constructor.
    pub circuits: &'a compact_circuit::CircuitProgram,
}

#[derive(Debug, Clone)]
pub struct GeneratedTs {
    /// TypeScript source generated directly from the `oxc` TS AST.
    pub ts: String,
    /// JavaScript ESM output produced by `oxc_transformer` type-stripping + `oxc_codegen`.
    pub js: String,
    /// TypeScript declaration file produced by `oxc_isolated_declarations` + `oxc_codegen`.
    pub dts: String,
    /// VLQ Source Map v3 JSON mapping `index.js` back to the `.compact` source.
    pub source_map: String,
}

/// Default runtime module specifier imported by generated TypeScript/JavaScript contracts.
pub const DEFAULT_RUNTIME_MODULE: &str = "@rvcas/midnight/compact";

pub fn generate_ts(input: &TsCodegenInput<'_>) -> Result<GeneratedTs, TsCodegenError> {
    generate_ts_with_runtime(input, DEFAULT_RUNTIME_MODULE)
}

/// Generate TypeScript, JavaScript ESM, `.d.ts`, and source map importing `runtime_module`
/// (defaults to `"@rvcas/midnight/compact"`).
pub fn generate_ts_with_runtime(
    input: &TsCodegenInput<'_>,
    runtime_module: &str,
) -> Result<GeneratedTs, TsCodegenError> {
    let allocator = Allocator::default();
    let emitter = TsEmitter::new(&allocator, input, runtime_module);
    let mut ts_program = emitter.build_program();

    // 1. Emit TypeScript source directly from the typed oxc AST.
    let ts = Codegen::new()
        .with_options(CodegenOptions::default())
        .build(&ts_program)
        .code;

    // 2. Derive `.d.ts` directly from the same TS AST via oxc_isolated_declarations.
    let dts_ret = IsolatedDeclarations::new(&allocator, IsolatedDeclarationsOptions::default())
        .build(&ts_program);
    if !dts_ret.diagnostics.is_empty() {
        let msgs: Vec<_> = dts_ret.diagnostics.iter().map(|d| d.to_string()).collect();
        return Err(TsCodegenError::IsolatedDeclarations(msgs));
    }
    let dts = Codegen::new()
        .with_options(CodegenOptions::default())
        .build(&dts_ret.program)
        .code;

    // 3. Strip TypeScript types in-place via oxc_semantic + oxc_transformer.
    let sem_ret = SemanticBuilder::new()
        .with_enum_eval(true)
        .build(&ts_program);
    let scoping = sem_ret.semantic.into_scoping();
    let tx_opts = TransformOptions::default();
    let tx_ret = Transformer::new(&allocator, Path::new("index.ts"), &tx_opts)
        .build_with_scoping(scoping, &mut ts_program);
    if !tx_ret.diagnostics.is_empty() {
        let msgs: Vec<_> = tx_ret.diagnostics.iter().map(|d| d.to_string()).collect();
        return Err(TsCodegenError::Transform(msgs));
    }

    // 4. Emit ESM JS + Source Map v3 referencing the original `.compact` source file.
    let js_opts = CodegenOptions {
        source_map_path: Some(PathBuf::from(input.source_name)),
        ..CodegenOptions::default()
    };
    let js_ret = Codegen::new().with_options(js_opts).build(&ts_program);
    let source_map = js_ret
        .map
        .map(|m| m.to_json_string())
        .unwrap_or_else(|| "{}".to_owned());

    Ok(GeneratedTs {
        ts,
        js: js_ret.code,
        dts,
        source_map,
    })
}

struct TsEmitter<'a, 'b> {
    builder: AstBuilder<'a>,
    input: &'b TsCodegenInput<'b>,
    runtime_module: &'b str,
}

impl<'a> GetAstBuilder<'a> for TsEmitter<'a, '_> {
    type Builder = AstBuilder<'a>;

    fn builder(&self) -> &AstBuilder<'a> {
        &self.builder
    }
}

impl<'a> GetAllocator<'a> for TsEmitter<'a, '_> {
    fn allocator(&self) -> &'a Allocator {
        self.builder.allocator()
    }
}

impl<'a, 'b> TsEmitter<'a, 'b> {
    fn new(
        allocator: &'a Allocator,
        input: &'b TsCodegenInput<'b>,
        runtime_module: &'b str,
    ) -> Self {
        Self {
            builder: AstBuilder::new(allocator),
            input,
            runtime_module,
        }
    }

    fn oxc_span(&self, span: CompactSpan) -> Span {
        let max = self.input.source_text.len() as u32;
        Span::new(span.start.min(max), span.end.min(max))
    }

    fn ident(&self, name: &str) -> Ident<'a> {
        Ident::from_str_in(name, self)
    }

    fn str_atom(&self, text: &str) -> Str<'a> {
        Str::from_str_in(text, self)
    }

    fn expr_ident(&self, span: Span, name: &str) -> Expression<'a> {
        Expression::new_identifier(span, self.ident(name), self)
    }

    fn expr_str(&self, span: Span, text: &str) -> Expression<'a> {
        Expression::new_string_literal(span, self.str_atom(text), None, self)
    }

    fn expr_num(&self, span: Span, value: f64) -> Expression<'a> {
        Expression::new_numeric_literal(span, value, None, NumberBase::Decimal, self)
    }

    fn expr_bool(&self, span: Span, value: bool) -> Expression<'a> {
        Expression::new_boolean_literal(span, value, self)
    }

    fn expr_member(&self, span: Span, object: Expression<'a>, prop: &str) -> Expression<'a> {
        Expression::StaticMemberExpression(StaticMemberExpression::boxed(
            span,
            object,
            IdentifierName::new(span, self.ident(prop), self),
            false,
            self,
        ))
    }

    fn expr_call(
        &self,
        span: Span,
        callee: Expression<'a>,
        args: ArenaVec<'a, Argument<'a>>,
    ) -> Expression<'a> {
        Expression::new_call_expression(span, callee, None, args, false, self)
    }

    fn binding_ident(&self, span: Span, name: &str) -> BindingPattern<'a> {
        BindingPattern::new_binding_identifier(span, self.ident(name), self)
    }

    fn ts_type_ref(&self, name: &str, type_args: Option<ArenaVec<'a, TSType<'a>>>) -> TSType<'a> {
        let type_name = TSTypeName::new_identifier_reference(SPAN, self.ident(name), self);
        let type_arguments =
            type_args.map(|params| TSTypeParameterInstantiation::boxed(SPAN, params, self));
        TSType::new_ts_type_reference(SPAN, type_name, type_arguments, self)
    }

    fn ts_runtime_type(
        &self,
        name: &str,
        type_args: Option<ArenaVec<'a, TSType<'a>>>,
    ) -> TSType<'a> {
        let qualified = TSQualifiedName::boxed(
            SPAN,
            TSTypeName::new_identifier_reference(SPAN, self.ident("__compactRuntime"), self),
            IdentifierName::new(SPAN, self.ident(name), self),
            self,
        );
        let type_arguments =
            type_args.map(|params| TSTypeParameterInstantiation::boxed(SPAN, params, self));
        TSType::new_ts_type_reference(
            SPAN,
            TSTypeName::QualifiedName(qualified),
            type_arguments,
            self,
        )
    }

    fn ts_type_annotation(
        &self,
        ty: TSType<'a>,
    ) -> oxc_allocator::ArenaBox<'a, TSTypeAnnotation<'a>> {
        TSTypeAnnotation::boxed(SPAN, ty, self)
    }

    fn ts_type_param(&self, name: &str) -> TSTypeParameter<'a> {
        TSTypeParameter::new(
            SPAN,
            BindingIdentifier::new(SPAN, self.ident(name), self),
            None,
            None,
            false,
            false,
            false,
            self,
        )
    }

    fn hir_type_to_ts(&self, ty: &Type) -> TSType<'a> {
        match ty {
            Type::Field | Type::Uint(_) | Type::CurveField(_) => {
                TSType::new_ts_big_int_keyword(SPAN, self)
            }
            Type::CurvePoint(curve) => self.ts_runtime_type(curve.point_type_name(), None),
            Type::Boolean => TSType::new_ts_boolean_keyword(SPAN, self),
            Type::Bytes(_) => self.ts_type_ref("Uint8Array", None),
            Type::Opaque(ts_ty) => match ts_ty.as_str() {
                "string" => TSType::new_ts_string_keyword(SPAN, self),
                other => self.ts_type_ref(other, None),
            },
            Type::Vector(len, elem) => {
                let mut ts_elems = ArenaVec::with_capacity_in(*len as usize, self);
                for _ in 0..*len {
                    ts_elems.push(TSTupleElement::from(self.hir_type_to_ts(elem)));
                }
                TSType::new_ts_tuple_type(SPAN, ts_elems, self)
            }
            Type::Enum(id) => {
                let decl = self.input.program.enum_decl(*id);
                self.ts_type_ref(&decl.name, None)
            }
            Type::Struct(id) => {
                let decl = self.input.program.struct_decl(*id);
                self.ts_type_ref(&decl.name, None)
            }
            Type::NewType(id) => {
                let decl = self.input.program.new_type_decl(*id);
                self.ts_type_ref(&decl.name, None)
            }
            Type::Contract(_) => {
                let mut members = ArenaVec::with_capacity_in(1, self);
                members.push(TSSignature::new_ts_property_signature(
                    SPAN,
                    false,
                    false,
                    false,
                    PropertyKey::StaticIdentifier(IdentifierName::boxed(
                        SPAN,
                        self.ident("bytes"),
                        self,
                    )),
                    Some(self.ts_type_annotation(self.ts_type_ref("Uint8Array", None))),
                    self,
                ));
                TSType::new_ts_type_literal(SPAN, members, self)
            }
            Type::Maybe(inner) => {
                let mut targs = ArenaVec::with_capacity_in(1, self);
                targs.push(self.hir_type_to_ts(inner));
                self.ts_type_ref("Maybe", Some(targs))
            }
            Type::Either(left, right) => {
                let mut targs = ArenaVec::with_capacity_in(2, self);
                targs.push(self.hir_type_to_ts(left));
                targs.push(self.hir_type_to_ts(right));
                self.ts_type_ref("Either", Some(targs))
            }
            Type::MerkleTreeDigest => self.ts_runtime_type("MerkleTreeDigest", None),
            Type::MerkleTreePathEntry => self.ts_runtime_type("MerkleTreePathEntry", None),
            Type::MerkleTreePath(_, leaf) => {
                let mut targs = ArenaVec::with_capacity_in(1, self);
                targs.push(self.hir_type_to_ts(leaf));
                self.ts_runtime_type("MerkleTreePath", Some(targs))
            }
            Type::Tuple(elems) => {
                let mut ts_elems = ArenaVec::with_capacity_in(elems.len(), self);
                for elem in elems {
                    ts_elems.push(TSTupleElement::from(self.hir_type_to_ts(elem)));
                }
                TSType::new_ts_tuple_type(SPAN, ts_elems, self)
            }
        }
    }

    fn uses_maybe(&self) -> bool {
        fn ty_uses_maybe(ty: &Type) -> bool {
            match ty {
                Type::Maybe(_) => true,
                Type::Vector(_, e) => ty_uses_maybe(e),
                Type::Tuple(es) => es.iter().any(ty_uses_maybe),
                _ => false,
            }
        }
        fn adt_uses_maybe(adt: &LedgerAdt, exported_root: bool) -> bool {
            match adt {
                LedgerAdt::Cell(ty) | LedgerAdt::Set(ty) => ty_uses_maybe(ty),
                LedgerAdt::Counter | LedgerAdt::Kernel => false,
                LedgerAdt::List(ty) => exported_root || ty_uses_maybe(ty),
                LedgerAdt::Map { key, value } => {
                    ty_uses_maybe(key) || adt_uses_maybe(value, exported_root)
                }
                LedgerAdt::MerkleTree { value, .. }
                | LedgerAdt::HistoricMerkleTree { value, .. } => ty_uses_maybe(value),
            }
        }
        self.input
            .program
            .exported_stdlib_types
            .iter()
            .any(|s| s == "Maybe")
            || self.input.program.circuits.iter().any(|c| {
                ty_uses_maybe(&c.ret_type) || c.params.iter().any(|p| ty_uses_maybe(&p.ty))
            })
            || self
                .input
                .program
                .ledger_fields
                .iter()
                .any(|f| adt_uses_maybe(&f.adt, f.exported))
            || self.input.program.witnesses.iter().any(|w| {
                ty_uses_maybe(&w.ret_type) || w.params.iter().any(|p| ty_uses_maybe(&p.ty))
            })
    }

    fn build_maybe_type(&self, exported: bool) -> Statement<'a> {
        let mut tparams = ArenaVec::with_capacity_in(1, self);
        tparams.push(self.ts_type_param("T"));
        let mut members = ArenaVec::with_capacity_in(2, self);
        members.push(TSSignature::new_ts_property_signature(
            SPAN,
            false,
            false,
            false,
            PropertyKey::StaticIdentifier(IdentifierName::boxed(SPAN, self.ident("is_some"), self)),
            Some(self.ts_type_annotation(TSType::new_ts_boolean_keyword(SPAN, self))),
            self,
        ));
        members.push(TSSignature::new_ts_property_signature(
            SPAN,
            false,
            false,
            false,
            PropertyKey::StaticIdentifier(IdentifierName::boxed(SPAN, self.ident("value"), self)),
            Some(self.ts_type_annotation(self.ts_type_ref("T", None))),
            self,
        ));
        let obj = TSType::new_ts_type_literal(SPAN, members, self);
        let type_parameters = Some(TSTypeParameterDeclaration::boxed(SPAN, tparams, self));
        let decl = Declaration::new_ts_type_alias_declaration(
            SPAN,
            BindingIdentifier::new(SPAN, self.ident("Maybe"), self),
            type_parameters,
            obj,
            false,
            self,
        );
        if exported {
            Statement::new_export_declaration(SPAN, decl, self)
        } else {
            Statement::from(decl)
        }
    }

    fn uses_either(&self) -> bool {
        fn ty_uses_either(ty: &Type) -> bool {
            match ty {
                Type::Either(_, _) => true,
                Type::Maybe(e) | Type::Vector(_, e) => ty_uses_either(e),
                Type::Tuple(es) => es.iter().any(ty_uses_either),
                _ => false,
            }
        }
        fn adt_uses_either(adt: &LedgerAdt) -> bool {
            match adt {
                LedgerAdt::Cell(ty) | LedgerAdt::Set(ty) | LedgerAdt::List(ty) => {
                    ty_uses_either(ty)
                }
                LedgerAdt::Counter | LedgerAdt::Kernel => false,
                LedgerAdt::Map { key, value } => ty_uses_either(key) || adt_uses_either(value),
                LedgerAdt::MerkleTree { value, .. }
                | LedgerAdt::HistoricMerkleTree { value, .. } => ty_uses_either(value),
            }
        }
        self.input
            .program
            .exported_stdlib_types
            .iter()
            .any(|s| s == "Either")
            || self.input.program.circuits.iter().any(|c| {
                ty_uses_either(&c.ret_type) || c.params.iter().any(|p| ty_uses_either(&p.ty))
            })
            || self
                .input
                .program
                .ledger_fields
                .iter()
                .any(|f| adt_uses_either(&f.adt))
            || self.input.program.witnesses.iter().any(|w| {
                ty_uses_either(&w.ret_type) || w.params.iter().any(|p| ty_uses_either(&p.ty))
            })
            || self
                .input
                .program
                .structs
                .iter()
                .any(|s| s.fields.iter().any(|f| ty_uses_either(&f.ty)))
    }

    fn build_either_type(&self, exported: bool) -> Statement<'a> {
        let mut tparams = ArenaVec::with_capacity_in(2, self);
        tparams.push(self.ts_type_param("A"));
        tparams.push(self.ts_type_param("B"));
        let mut members = ArenaVec::with_capacity_in(3, self);
        members.push(TSSignature::new_ts_property_signature(
            SPAN,
            false,
            false,
            false,
            PropertyKey::StaticIdentifier(IdentifierName::boxed(SPAN, self.ident("is_left"), self)),
            Some(self.ts_type_annotation(TSType::new_ts_boolean_keyword(SPAN, self))),
            self,
        ));
        members.push(TSSignature::new_ts_property_signature(
            SPAN,
            false,
            false,
            false,
            PropertyKey::StaticIdentifier(IdentifierName::boxed(SPAN, self.ident("left"), self)),
            Some(self.ts_type_annotation(self.ts_type_ref("A", None))),
            self,
        ));
        members.push(TSSignature::new_ts_property_signature(
            SPAN,
            false,
            false,
            false,
            PropertyKey::StaticIdentifier(IdentifierName::boxed(SPAN, self.ident("right"), self)),
            Some(self.ts_type_annotation(self.ts_type_ref("B", None))),
            self,
        ));
        let obj = TSType::new_ts_type_literal(SPAN, members, self);
        let type_parameters = Some(TSTypeParameterDeclaration::boxed(SPAN, tparams, self));
        let decl = Declaration::new_ts_type_alias_declaration(
            SPAN,
            BindingIdentifier::new(SPAN, self.ident("Either"), self),
            type_parameters,
            obj,
            false,
            self,
        );
        if exported {
            Statement::new_export_declaration(SPAN, decl, self)
        } else {
            Statement::from(decl)
        }
    }

    fn build_program(&self) -> Program<'a> {
        let mut body = ArenaVec::new_in(self);

        // import * as __compactRuntime from '<runtime_module>';
        body.push(self.build_runtime_import());

        // Emit standard library types such as `export type Maybe<T> = { is_some: boolean; value: T };`
        if self.uses_maybe() {
            let exported = self
                .input
                .program
                .exported_stdlib_types
                .iter()
                .any(|s| s == "Maybe");
            body.push(self.build_maybe_type(exported));
        }
        if self.uses_either() {
            let exported = self
                .input
                .program
                .exported_stdlib_types
                .iter()
                .any(|s| s == "Either");
            body.push(self.build_either_type(exported));
        }

        // Emit enum declarations (exported if exported in Compact; still emitted locally if used).
        for enum_decl in &self.input.program.enums {
            body.push(self.build_enum_decl(enum_decl));
        }

        // Emit struct type aliases.
        for struct_decl in &self.input.program.structs {
            body.push(self.build_struct_decl(struct_decl));
        }

        // Emit nominal `new type` aliases.
        for nt_decl in &self.input.program.new_types {
            body.push(self.build_new_type_decl(nt_decl));
        }

        // export type Witnesses<T> = {};
        body.push(self.build_witnesses_type());

        // export type ImpureCircuits<T> = { ... };
        body.push(self.build_circuits_type("ImpureCircuits", true, true));

        // export type PureCircuits = { ... };
        body.push(self.build_pure_circuits_type());

        // export type Circuits<T> = { ... };
        body.push(self.build_circuits_type("Circuits", false, true));

        // export type Ledger = { readonly round: bigint; ... };
        body.push(self.build_ledger_type());

        // export const pureCircuits: PureCircuits = { ... };
        body.push(self.build_pure_circuits_const());

        // export const ledger = (state: __compactRuntime.StateValue): Ledger => ({ ... });
        body.push(self.build_ledger_fn());

        // export class Contract<T, W extends Witnesses<T> = Witnesses<T>> { ... }
        body.push(self.build_contract_class());

        // export const artifacts = { <circuit>: { ir, proverKey, verifierKey }, ... };
        if self
            .input
            .program
            .circuits
            .iter()
            .any(|c| c.exported && !c.pure)
        {
            body.push(self.build_artifacts_const());
        }

        // export const _expectedVk: Record<string, string> = { ... };
        if !self.input.verifier_key_hashes.is_empty() {
            body.push(self.build_expected_vk_const());
        }

        let source_text = self.builder.allocator().alloc_str(self.input.source_text);
        Program::new(
            SPAN,
            SourceType::ts(),
            source_text,
            ArenaVec::new_in(self),
            None,
            ArenaVec::new_in(self),
            body,
            self,
        )
    }

    fn build_runtime_import(&self) -> Statement<'a> {
        let mut specifiers = ArenaVec::with_capacity_in(1, self);
        specifiers.push(ImportDeclarationSpecifier::new_import_namespace_specifier(
            SPAN,
            BindingIdentifier::new(SPAN, self.ident("__compactRuntime"), self),
            self,
        ));
        Statement::new_import_declaration(
            SPAN,
            Some(specifiers),
            StringLiteral::new(SPAN, self.str_atom(self.runtime_module), None, self),
            None,
            None,
            ImportOrExportKind::Value,
            self,
        )
    }

    fn build_enum_decl(&self, decl: &EnumDecl) -> Statement<'a> {
        let span = self.oxc_span(decl.span);
        let mut members = ArenaVec::with_capacity_in(decl.variants.len(), self);
        for (idx, variant) in decl.variants.iter().enumerate() {
            members.push(TSEnumMember::new(
                SPAN,
                TSEnumMemberName::Identifier(IdentifierName::boxed(
                    SPAN,
                    self.ident(variant),
                    self,
                )),
                Some(self.expr_num(SPAN, idx as f64)),
                self,
            ));
        }
        let body = TSEnumBody::new(SPAN, members, self);
        let enum_decl = Declaration::new_ts_enum_declaration(
            span,
            BindingIdentifier::new(span, self.ident(&decl.name), self),
            body,
            false,
            false,
            self,
        );
        if decl.exported {
            Statement::new_export_declaration(span, enum_decl, self)
        } else {
            Statement::from(enum_decl)
        }
    }

    fn build_struct_decl(&self, decl: &StructDecl) -> Statement<'a> {
        let mut members = ArenaVec::with_capacity_in(decl.fields.len(), self);
        for f in &decl.fields {
            members.push(TSSignature::new_ts_property_signature(
                SPAN,
                false,
                false,
                false,
                PropertyKey::StaticIdentifier(IdentifierName::boxed(
                    SPAN,
                    self.ident(&f.name),
                    self,
                )),
                Some(self.ts_type_annotation(self.hir_type_to_ts(&f.ty))),
                self,
            ));
        }
        let obj = TSType::new_ts_type_literal(SPAN, members, self);
        let td = Declaration::new_ts_type_alias_declaration(
            self.oxc_span(decl.span),
            BindingIdentifier::new(SPAN, self.ident(&decl.name), self),
            None,
            obj,
            false,
            self,
        );
        if decl.exported {
            Statement::new_export_declaration(SPAN, td, self)
        } else {
            Statement::from(td)
        }
    }

    fn build_new_type_decl(&self, decl: &NewTypeDecl) -> Statement<'a> {
        let td = Declaration::new_ts_type_alias_declaration(
            self.oxc_span(decl.span),
            BindingIdentifier::new(SPAN, self.ident(&decl.name), self),
            None,
            self.hir_type_to_ts(&decl.inner),
            false,
            self,
        );
        if decl.exported {
            Statement::new_export_declaration(SPAN, td, self)
        } else {
            Statement::from(td)
        }
    }

    fn export_type_alias(
        &self,
        name: &str,
        type_params: Option<ArenaVec<'a, TSTypeParameter<'a>>>,
        ty: TSType<'a>,
    ) -> Statement<'a> {
        let type_parameters =
            type_params.map(|params| TSTypeParameterDeclaration::boxed(SPAN, params, self));
        let decl = Declaration::new_ts_type_alias_declaration(
            SPAN,
            BindingIdentifier::new(SPAN, self.ident(name), self),
            type_parameters,
            ty,
            false,
            self,
        );
        Statement::new_export_declaration(SPAN, decl, self)
    }

    fn export_const(&self, name: &str, ty: TSType<'a>, init: Expression<'a>) -> Statement<'a> {
        let declarator = VariableDeclarator::new(
            SPAN,
            self.binding_ident(SPAN, name),
            Some(self.ts_type_annotation(ty)),
            Some(init),
            false,
            self,
        );
        let mut declarators = ArenaVec::with_capacity_in(1, self);
        declarators.push(declarator);
        let decl = Declaration::new_variable_declaration(
            SPAN,
            VariableDeclarationKind::Const,
            declarators,
            false,
            self,
        );
        Statement::new_export_declaration(SPAN, decl, self)
    }

    fn build_witnesses_type(&self) -> Statement<'a> {
        let mut tparams = ArenaVec::with_capacity_in(1, self);
        tparams.push(self.ts_type_param("T"));
        let mut members = ArenaVec::with_capacity_in(self.input.program.witnesses.len(), self);
        for w in &self.input.program.witnesses {
            let mut params = ArenaVec::with_capacity_in(w.params.len() + 1, self);
            let mut ctx_args = ArenaVec::with_capacity_in(2, self);
            ctx_args.push(self.ts_type_ref("Ledger", None));
            ctx_args.push(self.ts_type_ref("T", None));
            params.push(FormalParameter::new(
                SPAN,
                ArenaVec::new_in(self),
                self.binding_ident(SPAN, "context"),
                Some(
                    self.ts_type_annotation(self.ts_runtime_type("WitnessContext", Some(ctx_args))),
                ),
                None,
                false,
                None,
                false,
                false,
                self,
            ));
            for p in &w.params {
                params.push(FormalParameter::new(
                    SPAN,
                    ArenaVec::new_in(self),
                    self.binding_ident(SPAN, &p.name),
                    Some(self.ts_type_annotation(self.hir_type_to_ts(&p.ty))),
                    None,
                    false,
                    None,
                    false,
                    false,
                    self,
                ));
            }
            let formal_params =
                FormalParameters::boxed(SPAN, FormalParameterKind::Signature, params, None, self);
            let mut ret_tuple = ArenaVec::with_capacity_in(2, self);
            ret_tuple.push(TSTupleElement::from(self.ts_type_ref("T", None)));
            ret_tuple.push(TSTupleElement::from(self.hir_type_to_ts(&w.ret_type)));
            let ret_ty = TSType::new_ts_tuple_type(SPAN, ret_tuple, self);
            members.push(TSSignature::new_ts_method_signature(
                SPAN,
                PropertyKey::StaticIdentifier(IdentifierName::boxed(
                    SPAN,
                    self.ident(&w.name),
                    self,
                )),
                false,
                false,
                TSMethodSignatureKind::Method,
                None,
                None,
                formal_params,
                Some(self.ts_type_annotation(ret_ty)),
                self,
            ));
        }
        let obj = TSType::new_ts_type_literal(SPAN, members, self);
        self.export_type_alias("Witnesses", Some(tparams), obj)
    }

    fn build_pure_circuits_type(&self) -> Statement<'a> {
        let mut members = ArenaVec::new_in(self);
        for circuit in &self.input.program.circuits {
            if circuit.exported && circuit.pure {
                members.push(self.build_circuit_method_signature(circuit, false));
            }
        }
        let lit = TSType::new_ts_type_literal(SPAN, members, self);
        self.export_type_alias("PureCircuits", None, lit)
    }

    fn build_circuits_type(
        &self,
        type_name: &str,
        impure_only: bool,
        with_context: bool,
    ) -> Statement<'a> {
        let mut tparams = ArenaVec::with_capacity_in(1, self);
        tparams.push(self.ts_type_param("T"));
        let mut members = ArenaVec::new_in(self);
        for circuit in &self.input.program.circuits {
            if !circuit.exported {
                continue;
            }
            if impure_only && circuit.pure {
                continue;
            }
            members.push(self.build_circuit_method_signature(circuit, with_context));
        }
        let lit = TSType::new_ts_type_literal(SPAN, members, self);
        self.export_type_alias(type_name, Some(tparams), lit)
    }

    fn build_circuit_method_signature(
        &self,
        circuit: &Circuit,
        with_context: bool,
    ) -> TSSignature<'a> {
        let mut params = ArenaVec::new_in(self);
        if with_context {
            let mut ctx_args = ArenaVec::with_capacity_in(1, self);
            ctx_args.push(self.ts_type_ref("T", None));
            params.push(FormalParameter::new(
                SPAN,
                ArenaVec::new_in(self),
                self.binding_ident(SPAN, "context"),
                Some(
                    self.ts_type_annotation(self.ts_runtime_type("CircuitContext", Some(ctx_args))),
                ),
                None,
                false,
                None,
                false,
                false,
                self,
            ));
        }
        for p in &circuit.params {
            params.push(FormalParameter::new(
                SPAN,
                ArenaVec::new_in(self),
                self.binding_ident(SPAN, &p.name),
                Some(self.ts_type_annotation(self.hir_type_to_ts(&p.ty))),
                None,
                false,
                None,
                false,
                false,
                self,
            ));
        }
        let formal_params =
            FormalParameters::boxed(SPAN, FormalParameterKind::Signature, params, None, self);
        let ret_ty = if with_context {
            let mut res_args = ArenaVec::with_capacity_in(2, self);
            res_args.push(self.ts_type_ref("T", None));
            res_args.push(self.hir_type_to_ts(&circuit.ret_type));
            self.ts_promise(self.ts_runtime_type("CircuitResults", Some(res_args)))
        } else {
            self.hir_type_to_ts(&circuit.ret_type)
        };
        TSSignature::new_ts_method_signature(
            SPAN,
            PropertyKey::StaticIdentifier(IdentifierName::boxed(
                SPAN,
                self.ident(&circuit.name),
                self,
            )),
            false,
            false,
            TSMethodSignatureKind::Method,
            None,
            None,
            formal_params,
            Some(self.ts_type_annotation(ret_ty)),
            self,
        )
    }

    /// Circuits and `initialState` are async so cross-contract calls can await.
    fn ts_promise(&self, inner: TSType<'a>) -> TSType<'a> {
        let mut args = ArenaVec::with_capacity_in(1, self);
        args.push(inner);
        self.ts_type_ref("Promise", Some(args))
    }

    fn ts_method_sig(
        &self,
        name: &str,
        params_spec: Vec<(&str, TSType<'a>)>,
        ret: TSType<'a>,
    ) -> TSSignature<'a> {
        let mut params = ArenaVec::with_capacity_in(params_spec.len(), self);
        for (pname, pty) in params_spec {
            params.push(FormalParameter::new(
                SPAN,
                ArenaVec::new_in(self),
                self.binding_ident(SPAN, pname),
                Some(self.ts_type_annotation(pty)),
                None,
                false,
                None,
                false,
                false,
                self,
            ));
        }
        let formal_params =
            FormalParameters::boxed(SPAN, FormalParameterKind::Signature, params, None, self);
        TSSignature::new_ts_method_signature(
            SPAN,
            PropertyKey::StaticIdentifier(IdentifierName::boxed(SPAN, self.ident(name), self)),
            false,
            false,
            TSMethodSignatureKind::Method,
            None,
            None,
            formal_params,
            Some(self.ts_type_annotation(ret)),
            self,
        )
    }

    fn ledger_adt_to_ts(&self, adt: &LedgerAdt) -> TSType<'a> {
        match adt {
            LedgerAdt::Cell(ty) => self.hir_type_to_ts(ty),
            LedgerAdt::Counter => TSType::new_ts_big_int_keyword(SPAN, self),
            LedgerAdt::Set(ty) => {
                let mut members = ArenaVec::with_capacity_in(3, self);
                members.push(self.ts_method_sig(
                    "isEmpty",
                    vec![],
                    TSType::new_ts_boolean_keyword(SPAN, self),
                ));
                members.push(self.ts_method_sig(
                    "size",
                    vec![],
                    TSType::new_ts_big_int_keyword(SPAN, self),
                ));
                members.push(self.ts_method_sig(
                    "member",
                    vec![("elem", self.hir_type_to_ts(ty))],
                    TSType::new_ts_boolean_keyword(SPAN, self),
                ));
                TSType::new_ts_type_literal(SPAN, members, self)
            }
            LedgerAdt::List(ty) => {
                let mut members = ArenaVec::with_capacity_in(3, self);
                members.push(self.ts_method_sig(
                    "isEmpty",
                    vec![],
                    TSType::new_ts_boolean_keyword(SPAN, self),
                ));
                members.push(self.ts_method_sig(
                    "length",
                    vec![],
                    TSType::new_ts_big_int_keyword(SPAN, self),
                ));
                let mut maybe_args = ArenaVec::with_capacity_in(1, self);
                maybe_args.push(self.hir_type_to_ts(ty));
                members.push(self.ts_method_sig(
                    "head",
                    vec![],
                    self.ts_type_ref("Maybe", Some(maybe_args)),
                ));
                TSType::new_ts_type_literal(SPAN, members, self)
            }
            LedgerAdt::Map { key, value } => {
                let mut members = ArenaVec::with_capacity_in(4, self);
                members.push(self.ts_method_sig(
                    "isEmpty",
                    vec![],
                    TSType::new_ts_boolean_keyword(SPAN, self),
                ));
                members.push(self.ts_method_sig(
                    "size",
                    vec![],
                    TSType::new_ts_big_int_keyword(SPAN, self),
                ));
                members.push(self.ts_method_sig(
                    "member",
                    vec![("key", self.hir_type_to_ts(key))],
                    TSType::new_ts_boolean_keyword(SPAN, self),
                ));
                members.push(self.ts_method_sig(
                    "lookup",
                    vec![("key", self.hir_type_to_ts(key))],
                    self.ledger_adt_to_ts(value),
                ));
                TSType::new_ts_type_literal(SPAN, members, self)
            }
            LedgerAdt::MerkleTree { .. } | LedgerAdt::HistoricMerkleTree { .. } => {
                let mut members = ArenaVec::with_capacity_in(2, self);
                members.push(self.ts_method_sig(
                    "isFull",
                    vec![],
                    TSType::new_ts_boolean_keyword(SPAN, self),
                ));
                members.push(self.ts_method_sig(
                    "checkRoot",
                    vec![("rt", self.ts_runtime_type("MerkleTreeDigest", None))],
                    TSType::new_ts_boolean_keyword(SPAN, self),
                ));
                TSType::new_ts_type_literal(SPAN, members, self)
            }
            LedgerAdt::Kernel => TSType::new_ts_unknown_keyword(SPAN, self),
        }
    }

    fn build_ledger_type(&self) -> Statement<'a> {
        let mut members = ArenaVec::new_in(self);
        for field in &self.input.program.ledger_fields {
            if !field.exported || matches!(field.adt, LedgerAdt::Kernel) {
                continue;
            }
            members.push(TSSignature::new_ts_property_signature(
                SPAN,
                false,
                false,
                true,
                PropertyKey::StaticIdentifier(IdentifierName::boxed(
                    SPAN,
                    self.ident(&field.name),
                    self,
                )),
                Some(self.ts_type_annotation(self.ledger_adt_to_ts(&field.adt))),
                self,
            ));
        }
        let lit = TSType::new_ts_type_literal(SPAN, members, self);
        self.export_type_alias("Ledger", None, lit)
    }

    fn build_pure_circuits_const(&self) -> Statement<'a> {
        let mut props = ArenaVec::new_in(self);
        for circuit in &self.input.program.circuits {
            if circuit.exported && circuit.pure {
                let func = self.build_pure_circuit_arrow(circuit);
                props.push(ObjectPropertyKind::new_object_property(
                    self.oxc_span(circuit.span),
                    PropertyKind::Init,
                    PropertyKey::StaticIdentifier(IdentifierName::boxed(
                        SPAN,
                        self.ident(&circuit.name),
                        self,
                    )),
                    func,
                    false,
                    false,
                    false,
                    self,
                ));
            }
        }
        let init = Expression::new_object_expression(SPAN, props, self);
        self.export_const("pureCircuits", self.ts_type_ref("PureCircuits", None), init)
    }

    fn build_pure_circuit_arrow(&self, circuit: &Circuit) -> Expression<'a> {
        let mut params = ArenaVec::with_capacity_in(circuit.params.len(), self);
        for p in &circuit.params {
            params.push(FormalParameter::new(
                self.oxc_span(p.span),
                ArenaVec::new_in(self),
                self.binding_ident(self.oxc_span(p.span), &p.name),
                Some(self.ts_type_annotation(self.hir_type_to_ts(&p.ty))),
                None,
                false,
                None,
                false,
                false,
                self,
            ));
        }
        let formal_params = FormalParameters::boxed(
            SPAN,
            FormalParameterKind::ArrowFormalParameters,
            params,
            None,
            self,
        );
        let mir = self
            .input
            .circuits
            .pure_circuits
            .iter()
            .find(|pc| pc.name == circuit.name)
            .unwrap_or_else(|| panic!("missing lowered pure MIR for circuit `{}`", circuit.name));
        let stmts =
            self.build_mir_circuit_body(&circuit.params, circuit.span, mir, mir::MirEmitMode::Pure);
        let body = FunctionBody::boxed(SPAN, ArenaVec::new_in(self), stmts, self);
        Expression::new_arrow_function_expression(
            self.oxc_span(circuit.span),
            false,
            None,
            formal_params,
            Some(self.ts_type_annotation(self.hir_type_to_ts(&circuit.ret_type))),
            ArrowFunctionBody::FunctionBody(body),
            self,
        )
    }

    fn build_ledger_fn(&self) -> Statement<'a> {
        let mut params = ArenaVec::with_capacity_in(1, self);
        params.push(FormalParameter::new(
            SPAN,
            ArenaVec::new_in(self),
            self.binding_ident(SPAN, "state"),
            Some(self.ts_type_annotation(self.ts_runtime_type("StateValue", None))),
            None,
            false,
            None,
            false,
            false,
            self,
        ));
        let formal_params = FormalParameters::boxed(
            SPAN,
            FormalParameterKind::ArrowFormalParameters,
            params,
            None,
            self,
        );

        let mut props = ArenaVec::new_in(self);
        for field in &self.input.program.ledger_fields {
            if !field.exported || matches!(field.adt, LedgerAdt::Kernel) || field.path.is_empty() {
                continue;
            }
            let path_expr = self.expr_num(SPAN, field.path[0] as f64);
            let decode_call = self.emit_adt_decoder(
                &field.adt,
                self.expr_ident(SPAN, "state"),
                path_expr,
                self.oxc_span(field.span),
            );
            props.push(ObjectPropertyKind::new_object_property(
                self.oxc_span(field.span),
                PropertyKind::Init,
                PropertyKey::StaticIdentifier(IdentifierName::boxed(
                    SPAN,
                    self.ident(&field.name),
                    self,
                )),
                decode_call,
                false,
                false,
                false,
                self,
            ));
        }

        let mut stmts = ArenaVec::with_capacity_in(1, self);
        stmts.push(Statement::new_return_statement(
            SPAN,
            Some(Expression::new_object_expression(SPAN, props, self)),
            self,
        ));
        let body = FunctionBody::boxed(SPAN, ArenaVec::new_in(self), stmts, self);

        let arrow = Expression::new_arrow_function_expression(
            SPAN,
            false,
            None,
            formal_params,
            Some(self.ts_type_annotation(self.ts_type_ref("Ledger", None))),
            ArrowFunctionBody::FunctionBody(body),
            self,
        );

        let mut sig_params = ArenaVec::with_capacity_in(1, self);
        sig_params.push(FormalParameter::new(
            SPAN,
            ArenaVec::new_in(self),
            self.binding_ident(SPAN, "state"),
            Some(self.ts_type_annotation(self.ts_runtime_type("StateValue", None))),
            None,
            false,
            None,
            false,
            false,
            self,
        ));
        let fn_type = TSType::new_ts_function_type(
            SPAN,
            None,
            None,
            FormalParameters::boxed(SPAN, FormalParameterKind::Signature, sig_params, None, self),
            self.ts_type_annotation(self.ts_type_ref("Ledger", None)),
            self,
        );

        self.export_const("ledger", fn_type, arrow)
    }

    fn emit_adt_decoder(
        &self,
        adt: &LedgerAdt,
        state_expr: Expression<'a>,
        path_expr: Expression<'a>,
        span: Span,
    ) -> Expression<'a> {
        let mut args = ArenaVec::new_in(self);
        args.push(Argument::from(state_expr));
        args.push(Argument::from(path_expr));
        let decode_fn = match adt {
            LedgerAdt::Counter => "decodeCounter",
            LedgerAdt::Cell(ty) => {
                args.push(Argument::from(self.emit_compact_type_codec(ty)));
                "decodeCell"
            }
            LedgerAdt::Set(elem_ty) => {
                args.push(Argument::from(self.emit_compact_type_codec(elem_ty)));
                "decodeSet"
            }
            LedgerAdt::List(elem_ty) => {
                args.push(Argument::from(self.emit_compact_type_codec(elem_ty)));
                args.push(Argument::from(self.default_expr_for_type(SPAN, elem_ty)));
                "decodeList"
            }
            LedgerAdt::Map { key, value } => {
                args.push(Argument::from(self.emit_compact_type_codec(key)));
                let mut cb_params = ArenaVec::with_capacity_in(2, self);
                cb_params.push(FormalParameter::new(
                    SPAN,
                    ArenaVec::new_in(self),
                    self.binding_ident(SPAN, "__s"),
                    None,
                    None,
                    false,
                    None,
                    false,
                    false,
                    self,
                ));
                cb_params.push(FormalParameter::new(
                    SPAN,
                    ArenaVec::new_in(self),
                    self.binding_ident(SPAN, "__p"),
                    None,
                    None,
                    false,
                    None,
                    false,
                    false,
                    self,
                ));
                let cb_formal = FormalParameters::boxed(
                    SPAN,
                    FormalParameterKind::ArrowFormalParameters,
                    cb_params,
                    None,
                    self,
                );
                let val_dec = self.emit_adt_decoder(
                    value,
                    self.expr_ident(SPAN, "__s"),
                    self.expr_ident(SPAN, "__p"),
                    SPAN,
                );
                let mut cb_stmts = ArenaVec::with_capacity_in(1, self);
                cb_stmts.push(Statement::new_return_statement(SPAN, Some(val_dec), self));
                let cb = Expression::new_arrow_function_expression(
                    SPAN,
                    false,
                    None,
                    cb_formal,
                    None,
                    ArrowFunctionBody::FunctionBody(FunctionBody::boxed(
                        SPAN,
                        ArenaVec::new_in(self),
                        cb_stmts,
                        self,
                    )),
                    self,
                );
                args.push(Argument::from(cb));
                "decodeMap"
            }
            LedgerAdt::MerkleTree { depth, .. } => {
                args.push(Argument::from(self.expr_num(SPAN, *depth as f64)));
                "decodeMerkleTree"
            }
            LedgerAdt::HistoricMerkleTree { depth, .. } => {
                args.push(Argument::from(self.expr_num(SPAN, *depth as f64)));
                "decodeHistoricMerkleTree"
            }
            LedgerAdt::Kernel => unreachable!("Kernel is skipped before emit_adt_decoder"),
        };
        self.expr_call(
            span,
            self.expr_member(SPAN, self.expr_ident(SPAN, "__compactRuntime"), decode_fn),
            args,
        )
    }

    fn emit_compact_type_codec(&self, ty: &Type) -> Expression<'a> {
        let rt_prop =
            |name: &str| self.expr_member(SPAN, self.expr_ident(SPAN, "__compactRuntime"), name);
        let new_rt = |name: &str, args: ArenaVec<'a, Argument<'a>>| {
            Expression::new_new_expression(SPAN, rt_prop(name), None, args, self)
        };
        let bigint_lit = |n: u64| {
            Expression::new_big_int_literal(
                SPAN,
                self.str_atom(&n.to_string()),
                None,
                oxc_syntax::number::BigintBase::Decimal,
                self,
            )
        };
        match self.input.program.underlying_type(ty) {
            Type::Field | Type::CurveField(CurveFieldKind::JubjubScalar) => {
                rt_prop("CompactTypeField")
            }
            Type::CurveField(CurveFieldKind::Curve25519Scalar) => {
                let mut args = ArenaVec::with_capacity_in(2, self);
                args.push(Argument::from(self.expr_num(SPAN, 26.0)));
                args.push(Argument::from(self.expr_num(SPAN, 7.0)));
                new_rt("CompactTypeSplitField", args)
            }
            Type::CurveField(_) => {
                let mut args = ArenaVec::with_capacity_in(2, self);
                args.push(Argument::from(self.expr_num(SPAN, 24.0)));
                args.push(Argument::from(self.expr_num(SPAN, 8.0)));
                new_rt("CompactTypeSplitField", args)
            }
            Type::Boolean => rt_prop("CompactTypeBoolean"),
            Type::Enum(_) => rt_prop("CompactTypeEnum"),
            Type::Uint(bits) => {
                let shift = Expression::new_binary_expression(
                    SPAN,
                    bigint_lit(1),
                    BinaryOperator::ShiftLeft,
                    bigint_lit(*bits as u64),
                    self,
                );
                let max_val = Expression::new_binary_expression(
                    SPAN,
                    Expression::new_parenthesized_expression(SPAN, shift, self),
                    BinaryOperator::Subtraction,
                    bigint_lit(1),
                    self,
                );
                let mut args = ArenaVec::with_capacity_in(2, self);
                args.push(Argument::from(max_val));
                args.push(Argument::from(
                    self.expr_num(SPAN, (*bits).div_ceil(8) as f64),
                ));
                new_rt("CompactTypeUnsignedInteger", args)
            }
            Type::Bytes(len) => {
                let mut args = ArenaVec::with_capacity_in(1, self);
                args.push(Argument::from(self.expr_num(SPAN, *len as f64)));
                new_rt("CompactTypeBytes", args)
            }
            Type::Contract(_) => rt_prop("CompactTypeContract"),
            Type::CurvePoint(CurveKind::Jubjub) => rt_prop("CompactTypeJubjubPoint"),
            Type::CurvePoint(curve) => {
                let split_codec = || {
                    let mut sa = ArenaVec::with_capacity_in(2, self);
                    sa.push(Argument::from(self.expr_num(SPAN, 24.0)));
                    sa.push(Argument::from(self.expr_num(SPAN, 8.0)));
                    new_rt("CompactTypeSplitField", sa)
                };
                let mut fields: Vec<(&str, Expression<'a>)> =
                    vec![("x", split_codec()), ("y", split_codec())];
                if matches!(curve, CurveKind::Secp256k1 | CurveKind::Secp256r1) {
                    fields.push(("identity", rt_prop("CompactTypeBoolean")));
                }
                let mut pairs = ArenaVec::with_capacity_in(fields.len(), self);
                for (fname, fcodec) in fields {
                    let mut pair = ArenaVec::with_capacity_in(2, self);
                    pair.push(ArrayExpressionElement::from(self.expr_str(SPAN, fname)));
                    pair.push(ArrayExpressionElement::from(fcodec));
                    pairs.push(ArrayExpressionElement::from(
                        Expression::new_array_expression(SPAN, pair, self),
                    ));
                }
                let mut args = ArenaVec::with_capacity_in(1, self);
                args.push(Argument::from(Expression::new_array_expression(
                    SPAN, pairs, self,
                )));
                new_rt("CompactTypeStruct", args)
            }
            Type::Opaque(ts_ty) => {
                if ts_ty == "string" {
                    rt_prop("CompactTypeOpaqueString")
                } else {
                    rt_prop("CompactTypeOpaqueUint8Array")
                }
            }
            Type::Vector(len, elem) => {
                let mut args = ArenaVec::with_capacity_in(2, self);
                args.push(Argument::from(self.expr_num(SPAN, *len as f64)));
                args.push(Argument::from(self.emit_compact_type_codec(elem)));
                new_rt("CompactTypeVector", args)
            }
            Type::Tuple(elems) => {
                let mut arr = ArenaVec::with_capacity_in(elems.len(), self);
                for elem in elems {
                    arr.push(ArrayExpressionElement::from(
                        self.emit_compact_type_codec(elem),
                    ));
                }
                let mut args = ArenaVec::with_capacity_in(1, self);
                args.push(Argument::from(Expression::new_array_expression(
                    SPAN, arr, self,
                )));
                new_rt("CompactTypeTuple", args)
            }
            Type::Struct(_)
            | Type::Maybe(_)
            | Type::Either(_, _)
            | Type::MerkleTreeDigest
            | Type::MerkleTreePathEntry
            | Type::MerkleTreePath(_, _) => {
                let fields = self.input.program.struct_fields_of(ty).unwrap_or_default();
                let mut pairs = ArenaVec::with_capacity_in(fields.len(), self);
                for (fname, fty) in fields {
                    let mut pair = ArenaVec::with_capacity_in(2, self);
                    pair.push(ArrayExpressionElement::from(self.expr_str(SPAN, &fname)));
                    pair.push(ArrayExpressionElement::from(
                        self.emit_compact_type_codec(&fty),
                    ));
                    pairs.push(ArrayExpressionElement::from(
                        Expression::new_array_expression(SPAN, pair, self),
                    ));
                }
                let mut args = ArenaVec::with_capacity_in(1, self);
                args.push(Argument::from(Expression::new_array_expression(
                    SPAN, pairs, self,
                )));
                new_rt("CompactTypeStruct", args)
            }
            Type::NewType(_) => unreachable!("underlying_type unwraps NewType"),
        }
    }

    fn build_contract_class(&self) -> Statement<'a> {
        let mut class_tparams = ArenaVec::with_capacity_in(2, self);
        class_tparams.push(self.ts_type_param("T"));
        let mut w_targs = ArenaVec::with_capacity_in(1, self);
        w_targs.push(self.ts_type_ref("T", None));
        let mut w_default_targs = ArenaVec::with_capacity_in(1, self);
        w_default_targs.push(self.ts_type_ref("T", None));
        class_tparams.push(TSTypeParameter::new(
            SPAN,
            BindingIdentifier::new(SPAN, self.ident("W"), self),
            Some(self.ts_type_ref("Witnesses", Some(w_targs))),
            Some(self.ts_type_ref("Witnesses", Some(w_default_targs))),
            false,
            false,
            false,
            self,
        ));

        let mut elements = ArenaVec::new_in(self);
        elements.push(self.class_prop("witnesses", self.ts_type_ref("W", None)));

        let mut c_targs = ArenaVec::with_capacity_in(1, self);
        c_targs.push(self.ts_type_ref("T", None));
        elements.push(self.class_prop("circuits", self.ts_type_ref("Circuits", Some(c_targs))));

        let mut ic_targs = ArenaVec::with_capacity_in(1, self);
        ic_targs.push(self.ts_type_ref("T", None));
        elements.push(self.class_prop(
            "impureCircuits",
            self.ts_type_ref("ImpureCircuits", Some(ic_targs)),
        ));

        elements.push(self.build_contract_constructor());
        elements.push(self.build_initial_state_method());

        let class = Class::boxed(
            SPAN,
            ClassType::ClassDeclaration,
            ArenaVec::new_in(self),
            Some(BindingIdentifier::new(SPAN, self.ident("Contract"), self)),
            Some(TSTypeParameterDeclaration::boxed(SPAN, class_tparams, self)),
            None,
            ArenaVec::new_in(self),
            ClassBody::boxed(SPAN, elements, self),
            false,
            false,
            self,
        );
        let decl = Declaration::ClassDeclaration(class);
        Statement::new_export_declaration(SPAN, decl, self)
    }

    fn class_prop(&self, name: &str, ty: TSType<'a>) -> ClassElement<'a> {
        ClassElement::new_property_definition(
            SPAN,
            PropertyDefinitionType::PropertyDefinition,
            ArenaVec::new_in(self),
            PropertyKey::StaticIdentifier(IdentifierName::boxed(SPAN, self.ident(name), self)),
            Some(self.ts_type_annotation(ty)),
            None,
            false,
            false,
            false,
            false,
            false,
            false,
            false,
            None,
            self,
        )
    }

    fn build_contract_constructor(&self) -> ClassElement<'a> {
        let mut params = ArenaVec::with_capacity_in(1, self);
        params.push(FormalParameter::new(
            SPAN,
            ArenaVec::new_in(self),
            self.binding_ident(SPAN, "witnesses"),
            Some(self.ts_type_annotation(self.ts_type_ref("W", None))),
            None,
            false,
            None,
            false,
            false,
            self,
        ));
        let formal_params = FormalParameters::boxed(
            SPAN,
            FormalParameterKind::FormalParameter,
            params,
            None,
            self,
        );

        let mut stmts = ArenaVec::new_in(self);
        stmts.push(self.assign_this_prop("witnesses", self.expr_ident(SPAN, "witnesses")));

        let mut impure_props = ArenaVec::new_in(self);
        let mut all_props = ArenaVec::new_in(self);
        for circuit in &self.input.program.circuits {
            if !circuit.exported {
                continue;
            }
            let all_val = if circuit.pure {
                self.build_pure_circuit_wrapper(circuit)
            } else {
                let handler = self.build_exported_circuit_handler(circuit);
                impure_props.push(ObjectPropertyKind::new_object_property(
                    self.oxc_span(circuit.span),
                    PropertyKind::Init,
                    PropertyKey::StaticIdentifier(IdentifierName::boxed(
                        SPAN,
                        self.ident(&circuit.name),
                        self,
                    )),
                    handler,
                    false,
                    false,
                    false,
                    self,
                ));
                self.expr_member(
                    SPAN,
                    self.expr_member(
                        SPAN,
                        Expression::new_this_expression(SPAN, self),
                        "impureCircuits",
                    ),
                    &circuit.name,
                )
            };
            all_props.push(ObjectPropertyKind::new_object_property(
                self.oxc_span(circuit.span),
                PropertyKind::Init,
                PropertyKey::StaticIdentifier(IdentifierName::boxed(
                    SPAN,
                    self.ident(&circuit.name),
                    self,
                )),
                all_val,
                false,
                false,
                false,
                self,
            ));
        }

        stmts.push(self.assign_this_prop(
            "impureCircuits",
            Expression::new_object_expression(SPAN, impure_props, self),
        ));
        stmts.push(self.assign_this_prop(
            "circuits",
            Expression::new_object_expression(SPAN, all_props, self),
        ));

        let body = FunctionBody::boxed(SPAN, ArenaVec::new_in(self), stmts, self);
        let func = Function::boxed(
            SPAN,
            FunctionType::FunctionExpression,
            None,
            false,
            false,
            false,
            None,
            None,
            formal_params,
            None,
            Some(body),
            self,
        );

        ClassElement::new_method_definition(
            SPAN,
            MethodDefinitionType::MethodDefinition,
            ArenaVec::new_in(self),
            PropertyKey::StaticIdentifier(IdentifierName::boxed(
                SPAN,
                self.ident("constructor"),
                self,
            )),
            func,
            MethodDefinitionKind::Constructor,
            false,
            false,
            false,
            false,
            None,
            self,
        )
    }

    fn assign_this_prop(&self, prop: &str, value: Expression<'a>) -> Statement<'a> {
        let target = AssignmentTarget::StaticMemberExpression(StaticMemberExpression::boxed(
            SPAN,
            Expression::new_this_expression(SPAN, self),
            IdentifierName::new(SPAN, self.ident(prop), self),
            false,
            self,
        ));
        Statement::new_expression_statement(
            SPAN,
            Expression::new_assignment_expression(
                SPAN,
                AssignmentOperator::Assign,
                target,
                value,
                self,
            ),
            self,
        )
    }

    fn build_pure_circuit_wrapper(&self, circuit: &Circuit) -> Expression<'a> {
        let mut params = ArenaVec::with_capacity_in(circuit.params.len() + 1, self);
        let mut ctx_targs = ArenaVec::with_capacity_in(1, self);
        ctx_targs.push(self.ts_type_ref("T", None));
        params.push(FormalParameter::new(
            SPAN,
            ArenaVec::new_in(self),
            self.binding_ident(SPAN, "context"),
            Some(self.ts_type_annotation(self.ts_runtime_type("CircuitContext", Some(ctx_targs)))),
            None,
            false,
            None,
            false,
            false,
            self,
        ));
        let mut call_args = ArenaVec::with_capacity_in(circuit.params.len(), self);
        for p in &circuit.params {
            params.push(FormalParameter::new(
                self.oxc_span(p.span),
                ArenaVec::new_in(self),
                self.binding_ident(self.oxc_span(p.span), &p.name),
                Some(self.ts_type_annotation(self.hir_type_to_ts(&p.ty))),
                None,
                false,
                None,
                false,
                false,
                self,
            ));
            call_args.push(Argument::from(self.expr_ident(SPAN, &p.name)));
        }
        let formal_params = FormalParameters::boxed(
            SPAN,
            FormalParameterKind::ArrowFormalParameters,
            params,
            None,
            self,
        );
        let call = self.expr_call(
            SPAN,
            self.expr_member(SPAN, self.expr_ident(SPAN, "pureCircuits"), &circuit.name),
            call_args,
        );
        let mut stmts = ArenaVec::with_capacity_in(1, self);
        stmts.push(self.return_circuit_results(self.oxc_span(circuit.span), call));
        let mut res_targs = ArenaVec::with_capacity_in(2, self);
        res_targs.push(self.ts_type_ref("T", None));
        res_targs.push(self.hir_type_to_ts(&circuit.ret_type));
        let body = FunctionBody::boxed(SPAN, ArenaVec::new_in(self), stmts, self);
        Expression::new_arrow_function_expression(
            self.oxc_span(circuit.span),
            true,
            None,
            formal_params,
            Some(self.ts_type_annotation(
                self.ts_promise(self.ts_runtime_type("CircuitResults", Some(res_targs))),
            )),
            ArrowFunctionBody::FunctionBody(body),
            self,
        )
    }

    fn build_exported_circuit_handler(&self, circuit: &Circuit) -> Expression<'a> {
        let mut params = ArenaVec::with_capacity_in(circuit.params.len() + 1, self);
        let mut ctx_targs = ArenaVec::with_capacity_in(1, self);
        ctx_targs.push(self.ts_type_ref("T", None));
        params.push(FormalParameter::new(
            SPAN,
            ArenaVec::new_in(self),
            self.binding_ident(SPAN, "context"),
            Some(self.ts_type_annotation(self.ts_runtime_type("CircuitContext", Some(ctx_targs)))),
            None,
            false,
            None,
            false,
            false,
            self,
        ));
        for p in &circuit.params {
            params.push(FormalParameter::new(
                self.oxc_span(p.span),
                ArenaVec::new_in(self),
                self.binding_ident(self.oxc_span(p.span), &p.name),
                Some(self.ts_type_annotation(self.hir_type_to_ts(&p.ty))),
                None,
                false,
                None,
                false,
                false,
                self,
            ));
        }
        let formal_params = FormalParameters::boxed(
            SPAN,
            FormalParameterKind::ArrowFormalParameters,
            params,
            None,
            self,
        );

        let mir = self
            .input
            .circuits
            .circuits
            .iter()
            .chain(&self.input.circuits.extra_impure_circuits)
            .find(|pc| pc.name == circuit.name)
            .unwrap_or_else(|| panic!("missing lowered MIR for circuit `{}`", circuit.name));
        let stmts = self.build_mir_circuit_body(
            &circuit.params,
            circuit.span,
            mir,
            mir::MirEmitMode::Impure,
        );

        let mut res_targs = ArenaVec::with_capacity_in(2, self);
        res_targs.push(self.ts_type_ref("T", None));
        res_targs.push(self.hir_type_to_ts(&circuit.ret_type));

        let body = FunctionBody::boxed(SPAN, ArenaVec::new_in(self), stmts, self);
        Expression::new_arrow_function_expression(
            self.oxc_span(circuit.span),
            true,
            None,
            formal_params,
            Some(self.ts_type_annotation(
                self.ts_promise(self.ts_runtime_type("CircuitResults", Some(res_targs))),
            )),
            ArrowFunctionBody::FunctionBody(body),
            self,
        )
    }

    fn return_circuit_results(&self, span: Span, result_expr: Expression<'a>) -> Statement<'a> {
        let mut ret_props = ArenaVec::with_capacity_in(2, self);
        ret_props.push(ObjectPropertyKind::new_object_property(
            SPAN,
            PropertyKind::Init,
            PropertyKey::StaticIdentifier(IdentifierName::boxed(SPAN, self.ident("result"), self)),
            result_expr,
            false,
            false,
            false,
            self,
        ));
        ret_props.push(ObjectPropertyKind::new_object_property(
            SPAN,
            PropertyKind::Init,
            PropertyKey::StaticIdentifier(IdentifierName::boxed(SPAN, self.ident("context"), self)),
            self.expr_ident(SPAN, "context"),
            false,
            true,
            false,
            self,
        ));
        Statement::new_return_statement(
            span,
            Some(Expression::new_object_expression(SPAN, ret_props, self)),
            self,
        )
    }

    fn default_expr_for_type(&self, span: Span, ty: &Type) -> Expression<'a> {
        match ty {
            Type::Field | Type::Uint(_) | Type::CurveField(_) => Expression::new_big_int_literal(
                span,
                self.str_atom("0"),
                None,
                oxc_syntax::number::BigintBase::Decimal,
                self,
            ),
            Type::CurvePoint(curve) => {
                let zero = Expression::new_big_int_literal(
                    span,
                    self.str_atom("0"),
                    None,
                    oxc_syntax::number::BigintBase::Decimal,
                    self,
                );
                match curve {
                    CurveKind::Jubjub | CurveKind::Curve25519 => {
                        let one = Expression::new_big_int_literal(
                            span,
                            self.str_atom("1"),
                            None,
                            oxc_syntax::number::BigintBase::Decimal,
                            self,
                        );
                        let mut props = ArenaVec::with_capacity_in(2, self);
                        props.push(ObjectPropertyKind::new_object_property(
                            span,
                            PropertyKind::Init,
                            PropertyKey::StaticIdentifier(IdentifierName::boxed(
                                span,
                                self.ident("x"),
                                self,
                            )),
                            zero,
                            false,
                            false,
                            false,
                            self,
                        ));
                        props.push(ObjectPropertyKind::new_object_property(
                            span,
                            PropertyKind::Init,
                            PropertyKey::StaticIdentifier(IdentifierName::boxed(
                                span,
                                self.ident("y"),
                                self,
                            )),
                            one,
                            false,
                            false,
                            false,
                            self,
                        ));
                        Expression::new_object_expression(span, props, self)
                    }
                    CurveKind::Secp256k1 | CurveKind::Secp256r1 => {
                        let zero2 = Expression::new_big_int_literal(
                            span,
                            self.str_atom("0"),
                            None,
                            oxc_syntax::number::BigintBase::Decimal,
                            self,
                        );
                        let mut props = ArenaVec::with_capacity_in(3, self);
                        props.push(ObjectPropertyKind::new_object_property(
                            span,
                            PropertyKind::Init,
                            PropertyKey::StaticIdentifier(IdentifierName::boxed(
                                span,
                                self.ident("x"),
                                self,
                            )),
                            zero,
                            false,
                            false,
                            false,
                            self,
                        ));
                        props.push(ObjectPropertyKind::new_object_property(
                            span,
                            PropertyKind::Init,
                            PropertyKey::StaticIdentifier(IdentifierName::boxed(
                                span,
                                self.ident("y"),
                                self,
                            )),
                            zero2,
                            false,
                            false,
                            false,
                            self,
                        ));
                        props.push(ObjectPropertyKind::new_object_property(
                            span,
                            PropertyKind::Init,
                            PropertyKey::StaticIdentifier(IdentifierName::boxed(
                                span,
                                self.ident("identity"),
                                self,
                            )),
                            self.expr_bool(span, true),
                            false,
                            false,
                            false,
                            self,
                        ));
                        Expression::new_object_expression(span, props, self)
                    }
                }
            }
            Type::Boolean => self.expr_bool(span, false),
            Type::Opaque(ts_ty) => {
                if ts_ty == "string" {
                    self.expr_str(span, "")
                } else {
                    let mut args = ArenaVec::with_capacity_in(1, self);
                    args.push(Argument::from(self.expr_num(span, 0.0)));
                    Expression::new_new_expression(
                        span,
                        self.expr_ident(span, ts_ty),
                        None,
                        args,
                        self,
                    )
                }
            }
            Type::Bytes(len) => {
                let mut args = ArenaVec::with_capacity_in(1, self);
                args.push(Argument::from(self.expr_num(span, *len as f64)));
                Expression::new_new_expression(
                    span,
                    self.expr_ident(span, "Uint8Array"),
                    None,
                    args,
                    self,
                )
            }
            Type::Enum(id) => {
                let decl = self.input.program.enum_decl(*id);
                self.expr_member(span, self.expr_ident(span, &decl.name), &decl.variants[0])
            }
            Type::Tuple(elems) => {
                let mut arr = ArenaVec::with_capacity_in(elems.len(), self);
                for e in elems {
                    arr.push(ArrayExpressionElement::from(
                        self.default_expr_for_type(span, e),
                    ));
                }
                Expression::new_array_expression(span, arr, self)
            }
            Type::Vector(len, elem) => {
                let mut arr = ArenaVec::with_capacity_in(*len as usize, self);
                for _ in 0..*len {
                    arr.push(ArrayExpressionElement::from(
                        self.default_expr_for_type(span, elem),
                    ));
                }
                Expression::new_array_expression(span, arr, self)
            }
            Type::NewType(id) => {
                let inner = &self.input.program.new_type_decl(*id).inner;
                self.default_expr_for_type(span, inner)
            }
            Type::Contract(_) => {
                let mut props = ArenaVec::with_capacity_in(1, self);
                props.push(ObjectPropertyKind::new_object_property(
                    span,
                    PropertyKind::Init,
                    PropertyKey::StaticIdentifier(IdentifierName::boxed(
                        span,
                        self.ident("bytes"),
                        self,
                    )),
                    self.default_expr_for_type(span, &Type::Bytes(32)),
                    false,
                    false,
                    false,
                    self,
                ));
                Expression::new_object_expression(span, props, self)
            }
            Type::Struct(_)
            | Type::Maybe(_)
            | Type::Either(_, _)
            | Type::MerkleTreeDigest
            | Type::MerkleTreePathEntry
            | Type::MerkleTreePath(_, _) => {
                let fields = self.input.program.struct_fields_of(ty).unwrap_or_default();
                let mut props = ArenaVec::with_capacity_in(fields.len(), self);
                for (fname, fty) in fields {
                    props.push(ObjectPropertyKind::new_object_property(
                        span,
                        PropertyKind::Init,
                        PropertyKey::StaticIdentifier(IdentifierName::boxed(
                            span,
                            self.ident(&fname),
                            self,
                        )),
                        self.default_expr_for_type(span, &fty),
                        false,
                        false,
                        false,
                        self,
                    ));
                }
                Expression::new_object_expression(span, props, self)
            }
        }
    }

    fn make_vm_op(&self, name: &str, fields: Vec<(&str, Expression<'a>)>) -> Expression<'a> {
        let mut inner_props = ArenaVec::with_capacity_in(fields.len(), self);
        for (k, v) in fields {
            inner_props.push(ObjectPropertyKind::new_object_property(
                SPAN,
                PropertyKind::Init,
                PropertyKey::StaticIdentifier(IdentifierName::boxed(SPAN, self.ident(k), self)),
                v,
                false,
                false,
                false,
                self,
            ));
        }
        let mut outer_props = ArenaVec::with_capacity_in(1, self);
        outer_props.push(ObjectPropertyKind::new_object_property(
            SPAN,
            PropertyKind::Init,
            PropertyKey::StaticIdentifier(IdentifierName::boxed(SPAN, self.ident(name), self)),
            Expression::new_object_expression(SPAN, inner_props, self),
            false,
            false,
            false,
            self,
        ));
        Expression::new_object_expression(SPAN, outer_props, self)
    }

    fn build_initial_state_method(&self) -> ClassElement<'a> {
        let ctor = self.input.program.constructor.as_ref();
        let extra_params = ctor.map_or(0, |c| c.params.len());
        let mut params = ArenaVec::with_capacity_in(1 + extra_params, self);
        let mut ctx_targs = ArenaVec::with_capacity_in(1, self);
        ctx_targs.push(self.ts_type_ref("T", None));
        params.push(FormalParameter::new(
            SPAN,
            ArenaVec::new_in(self),
            self.binding_ident(SPAN, "context"),
            Some(
                self.ts_type_annotation(
                    self.ts_runtime_type("ConstructorContext", Some(ctx_targs)),
                ),
            ),
            None,
            false,
            None,
            false,
            false,
            self,
        ));
        if let Some(ctor) = ctor {
            for p in &ctor.params {
                params.push(FormalParameter::new(
                    self.oxc_span(p.span),
                    ArenaVec::new_in(self),
                    self.binding_ident(self.oxc_span(p.span), &p.name),
                    Some(self.ts_type_annotation(self.hir_type_to_ts(&p.ty))),
                    None,
                    false,
                    None,
                    false,
                    false,
                    self,
                ));
            }
        }
        let formal_params = FormalParameters::boxed(
            SPAN,
            FormalParameterKind::FormalParameter,
            params,
            None,
            self,
        );

        let mut ret_targs = ArenaVec::with_capacity_in(1, self);
        ret_targs.push(self.ts_type_ref("T", None));
        let ret_ty = self.ts_promise(self.ts_runtime_type("ConstructorResult", Some(ret_targs)));

        let mut stmts = ArenaVec::new_in(self);
        let mut slotted: Vec<(u32, &compact_hir::LedgerField)> = self
            .input
            .program
            .ledger_fields
            .iter()
            .filter(|f| !matches!(f.adt, LedgerAdt::Kernel) && !f.path.is_empty())
            .map(|f| (f.path[0], f))
            .collect();
        slotted.sort_by_key(|(slot, _)| *slot);
        if !slotted.is_empty() {
            let max_slot = slotted.last().map_or(0, |(s, _)| *s) as usize;
            let mut init_elems = vec![compact_circuit::ImpactStateValue::Null; max_slot + 1];
            for (slot, field) in slotted {
                init_elems[slot as usize] =
                    compact_circuit::adt_initial_state_value(self.input.program, &field.adt);
            }
            let init_json =
                self.emit_state_value_json(&compact_circuit::ImpactStateValue::Array(init_elems));
            let mut init_args = ArenaVec::with_capacity_in(2, self);
            init_args.push(Argument::from(self.expr_ident(SPAN, "context")));
            init_args.push(Argument::from(init_json));
            stmts.push(Statement::new_expression_statement(
                SPAN,
                self.expr_call(
                    SPAN,
                    self.expr_member(
                        SPAN,
                        self.expr_ident(SPAN, "__compactRuntime"),
                        "initContractState",
                    ),
                    init_args,
                ),
                self,
            ));
        }
        if let (Some(ctor), Some(ctor_mir)) = (ctor, &self.input.circuits.constructor) {
            stmts.extend(self.build_mir_circuit_body(
                &ctor.params,
                ctor.span,
                ctor_mir,
                mir::MirEmitMode::Constructor,
            ));
        }
        let mut call_args = ArenaVec::with_capacity_in(1, self);
        call_args.push(Argument::from(self.expr_ident(SPAN, "context")));
        let call = self.expr_call(
            SPAN,
            self.expr_member(
                SPAN,
                self.expr_ident(SPAN, "__compactRuntime"),
                "emptyContractState",
            ),
            call_args,
        );
        stmts.push(Statement::new_return_statement(SPAN, Some(call), self));
        let body = FunctionBody::boxed(SPAN, ArenaVec::new_in(self), stmts, self);

        let func = Function::boxed(
            SPAN,
            FunctionType::FunctionExpression,
            None,
            false,
            true,
            false,
            None,
            None,
            formal_params,
            Some(self.ts_type_annotation(ret_ty)),
            Some(body),
            self,
        );

        ClassElement::new_method_definition(
            SPAN,
            MethodDefinitionType::MethodDefinition,
            ArenaVec::new_in(self),
            PropertyKey::StaticIdentifier(IdentifierName::boxed(
                SPAN,
                self.ident("initialState"),
                self,
            )),
            func,
            MethodDefinitionKind::Method,
            false,
            false,
            false,
            false,
            None,
            self,
        )
    }

    fn build_relative_asset_url(&self, rel_path: &str) -> Expression<'a> {
        let import_meta_url = Expression::new_static_member_expression(
            SPAN,
            Expression::new_import_meta(SPAN, self),
            IdentifierName::new(SPAN, self.ident("url"), self),
            false,
            self,
        );
        let mut args = ArenaVec::with_capacity_in(2, self);
        args.push(Argument::from(self.expr_str(SPAN, rel_path)));
        args.push(Argument::from(import_meta_url));
        Expression::new_new_expression(SPAN, self.expr_ident(SPAN, "URL"), None, args, self)
    }

    fn build_artifacts_const(&self) -> Statement<'a> {
        let proof_circuits: Vec<&str> = self
            .input
            .program
            .circuits
            .iter()
            .filter(|c| c.exported && !c.pure)
            .map(|c| c.name.as_str())
            .collect();

        let mut props = ArenaVec::with_capacity_in(proof_circuits.len(), self);
        let mut type_members = ArenaVec::with_capacity_in(proof_circuits.len(), self);

        for name in proof_circuits {
            let mut circuit_props = ArenaVec::with_capacity_in(3, self);
            for (field, rel_path) in [
                ("ir", format!("../zkir/{name}.bzkir")),
                ("proverKey", format!("../keys/{name}.prover")),
                ("verifierKey", format!("../keys/{name}.verifier")),
            ] {
                circuit_props.push(ObjectPropertyKind::new_object_property(
                    SPAN,
                    PropertyKind::Init,
                    PropertyKey::StaticIdentifier(IdentifierName::boxed(
                        SPAN,
                        self.ident(field),
                        self,
                    )),
                    self.build_relative_asset_url(&rel_path),
                    false,
                    false,
                    false,
                    self,
                ));
            }
            props.push(ObjectPropertyKind::new_object_property(
                SPAN,
                PropertyKind::Init,
                PropertyKey::StaticIdentifier(IdentifierName::boxed(SPAN, self.ident(name), self)),
                Expression::new_object_expression(SPAN, circuit_props, self),
                false,
                false,
                false,
                self,
            ));

            let mut field_sigs = ArenaVec::with_capacity_in(3, self);
            for field in ["ir", "proverKey", "verifierKey"] {
                field_sigs.push(TSSignature::new_ts_property_signature(
                    SPAN,
                    false,
                    false,
                    true,
                    PropertyKey::StaticIdentifier(IdentifierName::boxed(
                        SPAN,
                        self.ident(field),
                        self,
                    )),
                    Some(self.ts_type_annotation(self.ts_type_ref("URL", None))),
                    self,
                ));
            }
            let circuit_ty = TSType::new_ts_type_literal(SPAN, field_sigs, self);
            type_members.push(TSSignature::new_ts_property_signature(
                SPAN,
                false,
                false,
                true,
                PropertyKey::StaticIdentifier(IdentifierName::boxed(SPAN, self.ident(name), self)),
                Some(self.ts_type_annotation(circuit_ty)),
                self,
            ));
        }

        let ty = TSType::new_ts_type_literal(SPAN, type_members, self);
        self.export_const(
            "artifacts",
            ty,
            Expression::new_object_expression(SPAN, props, self),
        )
    }

    fn build_expected_vk_const(&self) -> Statement<'a> {
        let mut props = ArenaVec::with_capacity_in(self.input.verifier_key_hashes.len(), self);
        for (name, hash) in self.input.verifier_key_hashes {
            props.push(ObjectPropertyKind::new_object_property(
                SPAN,
                PropertyKind::Init,
                PropertyKey::StaticIdentifier(IdentifierName::boxed(SPAN, self.ident(name), self)),
                self.expr_str(SPAN, hash),
                false,
                false,
                false,
                self,
            ));
        }
        let mut rec_args = ArenaVec::with_capacity_in(2, self);
        rec_args.push(TSType::new_ts_string_keyword(SPAN, self));
        rec_args.push(TSType::new_ts_string_keyword(SPAN, self));
        let ty = self.ts_type_ref("Record", Some(rec_args));
        self.export_const(
            "_expectedVk",
            ty,
            Expression::new_object_expression(SPAN, props, self),
        )
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use compact_parser::parse;
    use compact_sema::check;
    use compact_span::SourceMap;
    use compact_test_utils::assert_compact_snapshot;

    use super::{TsCodegenInput, generate_ts};

    fn compile_ts_bundle(src: &str) -> String {
        let mut sm = SourceMap::new();
        let id = sm.add_file("contract.compact", src);
        let file = sm.get(id);
        let parsed = parse(file);
        assert!(!parsed.diagnostics.has_errors());
        let checked = check(file, &parsed.ast);
        assert!(
            !checked.diagnostics.has_errors(),
            "unexpected sema errors: {:?}",
            checked.diagnostics
        );
        let circuits = compact_circuit::lower_to_circuits(&checked.program);
        let hashes = BTreeMap::new();
        let out = generate_ts(&TsCodegenInput {
            program: &checked.program,
            source_name: "contract.compact",
            source_text: src,
            verifier_key_hashes: &hashes,
            circuits: &circuits,
        })
        .unwrap();
        format!(
            "=== index.ts ===\n{}\n=== index.js ===\n{}\n=== index.d.ts ===\n{}",
            out.ts, out.js, out.dts
        )
    }

    #[test]
    fn codegen_counter_ts_js_dts() {
        assert_compact_snapshot!(
            r#"
            import CompactStandardLibrary;

            export ledger round: Counter;

            export circuit increment(): [] {
              round.increment(1);
            }
            "#,
            compile_ts_bundle
        );
    }

    #[test]
    fn codegen_cell_enum_ts_js_dts() {
        assert_compact_snapshot!(
            r#"
            import CompactStandardLibrary;

            export enum STATE { unset, set }

            export ledger value: Field;
            ledger state: STATE;

            circuit in_state(s: STATE): Boolean {
              return state == s;
            }

            export circuit set(v: Field): [] {
              assert(in_state(STATE.unset), "already set");
              value = disclose(v);
              state = STATE.set;
            }

            export circuit get(): Field {
              return in_state(STATE.set) ? value : 0 as Field;
            }
            "#,
            compile_ts_bundle
        );
    }

    #[test]
    fn codegen_tiny_contract() {
        assert_compact_snapshot!(
            r#"
            export {Maybe}
            export {set, get, clear, public_key}

            import CompactStandardLibrary;

            enum STATE { unset, set }

            ledger authority: Bytes<32>;
            export ledger value: Field;
            ledger state: STATE;

            constructor(v: Field) {
              const sk = private$secret_key();
              authority = public_key(sk);
              value = disclose(v);
              state = STATE.set;
            }

            witness private$secret_key(): Bytes<32>;

            circuit in_state(s: STATE): Boolean {
              return state == s;
            }

            circuit set(v: Field): [] {
              assert(in_state(STATE.unset), "set: attempted to overwrite recorded value");
              const sk = private$secret_key();
              const apk = public_key(sk);
              authority = apk;
              value = disclose(v);
              state = STATE.set;
            }

            circuit get(): Maybe<Field> {
              return in_state(STATE.set) ? some<Field>(value) : none<Field>();
            }

            circuit clear(): [] {
              assert(in_state(STATE.set), "clear: no value is currently recorded");
              const sk = private$secret_key();
              const apk = public_key(sk);
              assert(apk == authority, "clear: attempted clear without proper authorization");
              authority = default<Bytes<32>>;
              value = default<Field>;
              state = STATE.unset;
            }

            circuit public_key(sk: Bytes<32>): Bytes<32> {
              return disclose(persistentHash<Vector<2, Bytes<32>>>([pad(32, "lares:tiny:pk:"), sk]));
            }
            "#,
            compile_ts_bundle
        );
    }

    #[test]
    fn codegen_election_contract() {
        assert_compact_snapshot!(
            file: include_str!("../../../examples/election.compact"),
            compile_ts_bundle
        );
    }

    #[test]
    fn codegen_zerocash_contract() {
        assert_compact_snapshot!(
            file: include_str!("../../../examples/zerocash.compact"),
            compile_ts_bundle
        );
    }

    #[test]
    fn codegen_adt_showcase_contract() {
        assert_compact_snapshot!(
            file: include_str!("../../../examples/adt_showcase.compact"),
            compile_ts_bundle
        );
    }

    #[test]
    fn codegen_modules_and_generics() {
        assert_compact_snapshot!(
            r#"
            pragma language_version >= 0.16.0;

            import CompactStandardLibrary;

            export new type AccountId = Bytes<32>;
            struct Pair<A, B> {
              first: A;
              second: B;
            }

            module CounterMod<#N> {
              export ledger count: Counter;
              export circuit bump(): [] {
                for (const i of 0..N) {
                  count.increment(1);
                }
              }
            }

            import { bump as bump_two } from CounterMod<2>;
            export { bump_two }

            circuit first<A, B>(p: Pair<A, B>): A {
              return p.first;
            }

            export circuit sample(acct: AccountId, v: Vector<3, Field>): [Field, Vector<2, Field>] {
              const p: Pair<Field, AccountId> = Pair<Field, AccountId>{ first: v[0], second: acct };
              const idx = 2;
              bump_two();
              return [first<Field, AccountId>(p) + v[idx], slice<2>(v, 1)];
            }
            "#,
            compile_ts_bundle
        );
    }

    #[test]
    fn codegen_patterns_map_fold_and_either() {
        assert_compact_snapshot!(
            file: include_str!("../../../examples/functional_patterns.compact"),
            compile_ts_bundle
        );
    }

    #[test]
    fn codegen_kernel_block_time_and_tokens() {
        assert_compact_snapshot!(
            file: include_str!("../../../examples/token_vault.compact"),
            compile_ts_bundle
        );
    }

    #[test]
    fn codegen_crypto_curves_and_signatures() {
        assert_compact_snapshot!(
            file: include_str!("../../../examples/crypto_curves.compact"),
            compile_ts_bundle
        );
    }

    #[test]
    fn codegen_composable_contracts_and_events() {
        assert_compact_snapshot!(
            file: include_str!("../../../examples/composable_events.compact"),
            compile_ts_bundle
        );
    }

    #[test]
    fn mir_codegen_emits_merged_query_ledger_for_ledger_opt() {
        let src = r#"
export ledger c1: Counter;
export ledger c2: Counter;
export circuit bump(): [] {
  c1.increment(1);
  c2.increment(2);
}
"#;
        let mut sm = compact_span::SourceMap::new();
        let file_id = sm.add_file("mir.compact", src);
        let file = sm.get(file_id);
        let parsed = compact_parser::parse(file);
        let ast = parsed.diagnostics.into_result(parsed.ast).unwrap();
        let checked = compact_sema::check(file, &ast);
        let hir = checked.diagnostics.into_result(checked.program).unwrap();

        let circuits = compact_circuit::lower_to_circuits_with_options(
            &hir,
            compact_circuit::OptOptions {
                level: compact_circuit::OptLevel::O3,
                ledger_opt: true,
            },
        );
        assert!(circuits.circuits[0].ledger_optimized);

        let hashes = BTreeMap::new();
        let out = generate_ts(&TsCodegenInput {
            program: &hir,
            source_name: "mir.compact",
            source_text: src,
            verifier_key_hashes: &hashes,
            circuits: &circuits,
        })
        .unwrap();

        // Both increments merged into a single queryLedger call (emitted once in `impureCircuits`; `circuits` aliases it).
        assert_eq!(out.js.matches("queryLedger(").count(), 1, "{}", out.js);
    }
}
