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

use std::fmt::Write as _;

use compact_span::Span;
use soa_rs::{Soa, Soars};

/// Compact index into [`Ast::tokens`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub struct TokenIndex(pub u32);

impl TokenIndex {
    pub const NONE: Self = Self(u32::MAX);

    #[inline]
    pub const fn as_usize(self) -> usize {
        self.0 as usize
    }

    #[inline]
    pub const fn is_some(self) -> bool {
        self.0 != u32::MAX
    }
}

/// Compact index into [`Ast::nodes`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Default)]
pub struct NodeIndex(pub u32);

impl NodeIndex {
    pub const ROOT: Self = Self(0);
    pub const NONE: Self = Self(u32::MAX);

    #[inline]
    pub const fn as_usize(self) -> usize {
        self.0 as usize
    }

    #[inline]
    pub const fn is_some(self) -> bool {
        self.0 != u32::MAX
    }

    #[inline]
    pub const fn into_option(self) -> Option<Self> {
        if self.is_some() { Some(self) } else { None }
    }
}

/// Token tag produced by the Compact lexer.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum TokenTag {
    // Keywords
    Import,
    Export,
    Include,
    From,
    Prefix,
    Type,
    New,
    Ledger,
    Sealed,
    Circuit,
    Pure,
    Return,
    Witness,
    Pragma,
    Struct,
    Enum,
    Module,
    Const,
    If,
    Else,
    For,
    Assert,
    Disclose,
    True,
    False,
    Default,
    As,
    Contract,
    Implements,
    Constructor,
    Emit,

    // Identifiers and literals
    Ident,
    Nat,
    String,

    // Punctuation and operators
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    LAngle,
    RAngle,
    LtEq,
    GtEq,
    Colon,
    Semi,
    Comma,
    Dot,
    DotDot,
    DotDotDot,
    Hash,
    Question,
    Plus,
    PlusEq,
    Minus,
    MinusEq,
    Star,
    Eq,
    EqEq,
    FatArrow,
    BangEq,
    Bang,
    AmpAmp,
    PipePipe,

    // Special
    Reserved,
    Eof,
    Invalid,
}

impl TokenTag {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Import => "import",
            Self::Export => "export",
            Self::Include => "include",
            Self::From => "from",
            Self::Prefix => "prefix",
            Self::Type => "type",
            Self::New => "new",
            Self::Ledger => "ledger",
            Self::Sealed => "sealed",
            Self::Circuit => "circuit",
            Self::Pure => "pure",
            Self::Return => "return",
            Self::Witness => "witness",
            Self::Pragma => "pragma",
            Self::Struct => "struct",
            Self::Enum => "enum",
            Self::Module => "module",
            Self::Const => "const",
            Self::If => "if",
            Self::Else => "else",
            Self::For => "for",
            Self::Assert => "assert",
            Self::Disclose => "disclose",
            Self::True => "true",
            Self::False => "false",
            Self::Default => "default",
            Self::As => "as",
            Self::Contract => "contract",
            Self::Implements => "implements",
            Self::Constructor => "constructor",
            Self::Emit => "emit",
            Self::Ident => "identifier",
            Self::Nat => "integer literal",
            Self::String => "string literal",
            Self::LParen => "(",
            Self::RParen => ")",
            Self::LBrace => "{",
            Self::RBrace => "}",
            Self::LBracket => "[",
            Self::RBracket => "]",
            Self::LAngle => "<",
            Self::RAngle => ">",
            Self::LtEq => "<=",
            Self::GtEq => ">=",
            Self::Colon => ":",
            Self::Semi => ";",
            Self::Comma => ",",
            Self::Dot => ".",
            Self::DotDot => "..",
            Self::DotDotDot => "...",
            Self::Hash => "#",
            Self::Question => "?",
            Self::Plus => "+",
            Self::PlusEq => "+=",
            Self::Minus => "-",
            Self::MinusEq => "-=",
            Self::Star => "*",
            Self::Eq => "=",
            Self::EqEq => "==",
            Self::FatArrow => "=>",
            Self::BangEq => "!=",
            Self::Bang => "!",
            Self::AmpAmp => "&&",
            Self::PipePipe => "||",
            Self::Reserved => "reserved keyword",
            Self::Eof => "end of file",
            Self::Invalid => "invalid token",
        }
    }
}

/// SoA token row.
#[derive(Soars, Debug, Clone, Copy, PartialEq, Eq)]
#[soa_derive(Debug)]
pub struct Token {
    pub tag: TokenTag,
    pub span: Span,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CommentKind {
    Line,
    Block,
}

/// Comment trivia stored out-of-band so the parser never skips comments in the hot token stream,
/// while the formatter can attach comments cleanly to the token they precede.
#[derive(Soars, Debug, Clone, Copy, PartialEq, Eq)]
#[soa_derive(Debug)]
pub struct Comment {
    pub kind: CommentKind,
    pub span: Span,
    pub before_token: TokenIndex,
}

/// Bitflags packed into `NodeData::rhs` for declaration modifiers.
pub mod decl_flags {
    pub const NONE: u32 = 0;
    pub const EXPORT: u32 = 1 << 0;
    pub const SEALED: u32 = 1 << 1;
    pub const PURE: u32 = 1 << 2;
    pub const NEW_TYPE: u32 = 1 << 3;
}

/// Tag identifying the syntactic form of an AST node.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum NodeTag {
    /// Program root: `data = (extra_start, extra_end)` listing top-level declarations.
    Root,
    /// `pragma <name> <version_expr>;`
    /// `main_token = pragma`, `data = (extra_start, semi_tok)`,
    /// `extra_data[extra_start..+2] = [name_tok, expr_node]`.
    PragmaDecl,
    /// Version atom `0.16.0` — `main_token = first_nat`, `data = (last_nat, 0)`.
    VersionAtom,
    /// Version unary `<`, `<=`, `>`, `>=`, `!` — `main_token = op_tok`, `data = (operand_node, 0)`.
    VersionUnary,
    /// Version binary `&&`, `||` — `main_token = op_tok`, `data = (lhs_node, rhs_node)`.
    VersionBinary,
    /// `include "<path>";` — `main_token = include`, `data = (path_str_tok, semi_tok)`.
    IncludeDecl,
    /// Generic parameter `T` or `#N` — `main_token = name_tok`, `data = (is_nat, hash_tok_or_NONE)`.
    GenericParam,
    /// `[export] module <name>[<gparams>] { <decls>* }`
    /// `main_token = module`, `data = (extra_start, flags)`,
    /// `extra_data[extra_start..+6] = [name_tok, gp_start, gp_end, decls_start, decls_end, rbrace_tok]`.
    ModuleDecl,
    /// `import [{ <item>, ... } from] (<name> | "<path>")[<gargs>] [prefix <p>];`
    /// `main_token = import`, `data = (extra_start, semi_tok)`,
    /// `extra_data[extra_start..+6] = [name_tok, gargs_start, gargs_end, prefix_tok_or_NONE, items_start, items_end]`.
    ImportDecl,
    /// `<name> [as <alias>]` inside an import selection — `main_token = name_tok`, `data = (alias_tok_or_NONE, 0)`.
    ImportItem,
    /// `export { <name>, ... }[;]` — `main_token = export`, `data = (names_start, names_end)`.
    ExportListDecl,
    /// `[export] [new] type <name>[<gparams>] = <type>;`
    /// `main_token = type`, `data = (extra_start, flags)`,
    /// `extra_data[extra_start..+5] = [name_tok, gp_start, gp_end, target_type_node, semi_tok]`.
    TypeDecl,
    /// `[export] enum <name> { <variant>, ... }`
    /// `main_token = enum`, `data = (extra_start, flags)`,
    /// `extra_data[extra_start..+3] = [name_tok, variants_start, variants_end]`.
    EnumDecl,
    /// `[export] struct <name>[<gparams>] { <field>: <type>; ... }`
    /// `main_token = struct`, `data = (extra_start, flags)`,
    /// `extra_data[extra_start..+5] = [name_tok, gp_start, gp_end, fields_start, fields_end]`.
    StructDecl,
    /// `<name>: <type>` inside a struct declaration — `main_token = name_tok`, `data = (type_node, 0)`.
    StructField,
    /// `[export] contract <name> { ([pure] circuit <name>(<params>): <ret>; ...)* }[;]`
    /// `main_token = contract`, `data = (extra_start, flags)`,
    /// `extra_data[extra_start..+4] = [name_tok, circuits_start, circuits_end, rbrace_tok]`.
    ContractDecl,
    /// `[pure] circuit <name>(<params>): <ret>` inside a `ContractDecl`
    /// `main_token = circuit`, `data = (extra_start, flags)`,
    /// `extra_data[extra_start..+4] = [name_tok, params_start, params_end, ret_type_node]`.
    ContractCircuit,
    /// `contract implements <type>;` — `main_token = contract`, `data = (type_node, semi_tok)`.
    ContractImplementsDecl,
    /// `[export] [sealed] ledger <name>: <type>;`
    /// `main_token = ledger`, `data = (extra_start, flags)`,
    /// `extra_data[extra_start..+2] = [name_tok, type_node]`.
    LedgerDecl,
    /// `[export] witness <name>[<gparams>](<params>): <ret_type>;`
    /// `main_token = witness`, `data = (extra_start, flags)`,
    /// `extra_data[extra_start..+6] = [name_tok, gp_start, gp_end, params_start, params_end, ret_type_node]`.
    WitnessDecl,
    /// `constructor(<params>) <block>`
    /// `main_token = constructor`, `data = (extra_start, 0)`,
    /// `extra_data[extra_start..+3] = [params_start, params_end, body_node]`.
    ConstructorDecl,
    /// `[export] [pure] circuit <name>[<gparams>](<params>): <ret_type> <block>`
    /// `main_token = circuit`, `data = (extra_start, flags)`,
    /// `extra_data[extra_start..+7] = [name_tok, gp_start, gp_end, params_start, params_end, ret_type_node, body_node]`.
    CircuitDecl,
    /// `<name>: <type>` — `main_token = name_tok`, `data = (type_node, 0)`.
    Param,
    /// Named type reference (e.g. `Counter`, `Field`) — `main_token = name_tok`.
    TypeNamed,
    /// Parameterized type (e.g. `Bytes<32>`, `Vector<2, Bytes<32>>`, `Maybe<Field>`)
    /// `main_token = name_tok`, `data = (args_start, args_end)`.
    TypeGeneric,
    /// Numeric type argument (e.g. `32` in `Bytes<32>`) — `main_token = nat_tok`.
    TypeNat,
    /// Numeric range type argument (e.g. `0..10` or `0..N` in `Uint<0..10>`)
    /// `main_token = '..'`, `data = (lo_node, hi_node)`.
    TypeRange,
    /// String type argument (e.g. `"string"` in `Opaque<"string">`) — `main_token = string_tok`.
    TypeString,
    /// Tuple type (e.g. `[]`, `[Field, Boolean]`) — `main_token = '['`, `data = (extra_start, extra_end)`.
    TypeTuple,
    /// Block `{ <stmt>* }` — `main_token = '{'`, `data = (extra_start, extra_end)`.
    Block,
    /// `if (<cond>) <then_block> [else <else_block_or_if>]`
    /// `main_token = if`, `data = (extra_start, 0)`,
    /// `extra_data[extra_start..+3] = [cond_expr, then_node, opt_else_node]`.
    IfStmt,
    /// `for (const <name> of <start>..<end>) <body>`
    /// `main_token = for`, `data = (extra_start, 0)`,
    /// `extra_data[extra_start..+4] = [name_tok, start_expr, end_expr, body_node]`.
    ForRangeStmt,
    /// `for (const <name> of <iter_expr>) <body>`
    /// `main_token = for`, `data = (extra_start, 0)`,
    /// `extra_data[extra_start..+3] = [name_tok, iter_expr, body_node]`.
    ForEachStmt,
    /// `const <pat>[: <type>] = <expr>;`
    /// `main_token = const`, `data = (extra_start, semi_tok)`,
    /// `extra_data[extra_start..+3] = [pat_node, opt_type_node, init_expr]`.
    ConstStmt,
    /// Identifier pattern `<name>` — `main_token = name_tok`.
    PatIdent,
    /// Tuple/vector destructuring pattern `[<pat?>, ...]` — `main_token = '['`, `data = (extra_start, extra_end)`.
    /// Elements may be `NodeIndex::NONE` for ignored slots (e.g. `[a, , c]`).
    PatTuple,
    /// Struct destructuring pattern `{ <field>[: <pat>], ... }` — `main_token = '{'`, `data = (extra_start, extra_end)`.
    PatStruct,
    /// Struct pattern field `<name>[: <pat>]` — `main_token = name_tok`, `data = (opt_pat_node, 0)`.
    PatStructField,
    /// `<lhs> (= | += | -=) <rhs>;` — `main_token = op_tok`, `data = (extra_start, semi_tok)`,
    /// `extra_data[extra_start..+2] = [lhs_node, rhs_node]`.
    AssignStmt,
    /// Expression statement `<expr>;` — `data = (expr_node, semi_tok)`.
    ExprStmt,
    /// `return [<expr>];` — `main_token = return`, `data = (opt_expr_node, semi_tok)`.
    ReturnStmt,
    /// Identifier expression — `main_token = ident_tok`.
    IdentExpr,
    /// Integer literal expression — `main_token = nat_tok`.
    IntLitExpr,
    /// Boolean literal expression (`true` / `false`) — `main_token = bool_tok`.
    BoolLitExpr,
    /// String literal expression — `main_token = string_tok`.
    StringLitExpr,
    /// Tuple / vector literal expression `[<expr>, ...]` — `main_token = '['`, `data = (extra_start, extra_end)`.
    TupleExpr,
    /// Member access `<lhs>.<field>` — `main_token = '.'`, `data = (lhs_node, field_tok)`.
    MemberExpr,
    /// Tuple/vector indexing `<base>[<index>]`
    /// `main_token = '['`, `data = (extra_start, rbracket_tok)`,
    /// `extra_data[extra_start..+2] = [base_node, index_node]`.
    IndexExpr,
    /// Call expression `<callee>(<args>)`
    /// `main_token = '('`, `data = (extra_start, rparen_tok)`,
    /// `extra_data[extra_start..+3] = [callee_node, args_start, args_end]`.
    CallExpr,
    /// Generic call expression `<callee><targs>(<args>)`
    /// `main_token = '('`, `data = (extra_start, rparen_tok)`,
    /// `extra_data[extra_start..+5] = [callee_node, targs_start, targs_end, args_start, args_end]`.
    GenericCallExpr,
    /// Unary expression `<op><expr>` — `main_token = op_tok`, `data = (operand_node, 0)`.
    UnaryExpr,
    /// Binary expression `<lhs> <op> <rhs>` — `main_token = op_tok`, `data = (lhs_node, rhs_node)`.
    BinaryExpr,
    /// Ternary expression `<cond> ? <then> : <else>`
    /// `main_token = '?'`, `data = (extra_start, 0)`,
    /// `extra_data[extra_start..+3] = [cond_node, then_node, else_node]`.
    TernaryExpr,
    /// Cast expression `<expr> as <type>` — `main_token = as`, `data = (expr_node, type_node)`.
    CastExpr,
    /// `default<T>` — `main_token = default`, `data = (type_node, rangle_tok)`.
    DefaultExpr,
    /// `assert(<cond>, <msg>)` — `main_token = assert`, `data = (extra_start, rparen_tok)`,
    /// `extra_data[extra_start..+2] = [cond_node, msg_node]`.
    AssertExpr,
    /// `disclose(<expr>)` — `main_token = disclose`, `data = (expr_node, rparen_tok)`.
    DiscloseExpr,
    /// `emit(<expr>)` — `main_token = emit`, `data = (expr_node, rparen_tok)`.
    EmitExpr,
    /// Struct literal `<Type> { (<field>: <expr> | ...<expr>), ... }`
    /// `main_token = '{'`, `data = (extra_start, rbrace_tok)`,
    /// `extra_data[extra_start..+3] = [type_node, fields_start, fields_end]`.
    StructLitExpr,
    /// Struct literal field `<name>: <expr>` — `main_token = name_tok`, `data = (value_expr, 0)`.
    StructLitField,
    /// Spread element `...<expr>` inside tuple/vector/bytes/struct literals — `main_token = '...'`, `data = (expr_node, 0)`.
    SpreadExpr,
    /// Byte array literal `Bytes[<elem>, ...]`
    /// `main_token = 'Bytes'`, `data = (extra_start, rbracket_tok)`,
    /// `extra_data[extra_start..+2] = [elems_start, elems_end]`.
    BytesLitExpr,
    /// Anonymous arrow circuit `(<params>)[: <ret_type>] => (<expr> | <block>)`
    /// `main_token = '=>'`, `data = (extra_start, lparen_tok)`,
    /// `extra_data[extra_start..+4] = [params_start, params_end, opt_ret_type_node, body_node]`.
    ArrowExpr,
}

/// Fixed-width payload stored alongside every AST node (Zig-style two-word `Data`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct NodeData {
    pub lhs: u32,
    pub rhs: u32,
}

impl NodeData {
    #[inline]
    pub const fn new(lhs: u32, rhs: u32) -> Self {
        Self { lhs, rhs }
    }
}

/// SoA AST node row.
#[derive(Soars, Debug, Clone, Copy, PartialEq, Eq)]
#[soa_derive(Debug)]
pub struct Node {
    pub tag: NodeTag,
    pub main_token: TokenIndex,
    pub data: NodeData,
}

/// Typed views decoded from [`Ast`] for ergonomic downstream traversal.
#[derive(Debug, Clone, Copy)]
pub struct PragmaDecl {
    pub pragma_token: TokenIndex,
    pub name_token: TokenIndex,
    pub expr: NodeIndex,
    pub semi_token: TokenIndex,
}

#[derive(Debug, Clone, Copy)]
pub struct IncludeDecl {
    pub include_token: TokenIndex,
    pub path_token: TokenIndex,
    pub semi_token: TokenIndex,
}

#[derive(Debug, Clone, Copy)]
pub struct GenericParam {
    pub name_token: TokenIndex,
    pub is_nat: bool,
    pub hash_token: Option<TokenIndex>,
}

#[derive(Debug, Clone, Copy)]
pub struct ModuleDecl {
    pub module_token: TokenIndex,
    pub name_token: TokenIndex,
    pub gparams_start: u32,
    pub gparams_end: u32,
    pub decls_start: u32,
    pub decls_end: u32,
    pub rbrace_token: TokenIndex,
    pub exported: bool,
}

#[derive(Debug, Clone, Copy)]
pub struct ImportDecl {
    pub import_token: TokenIndex,
    pub name_token: TokenIndex,
    pub gargs_start: u32,
    pub gargs_end: u32,
    pub prefix_token: Option<TokenIndex>,
    pub items_start: u32,
    pub items_end: u32,
    pub semi_token: TokenIndex,
}

#[derive(Debug, Clone, Copy)]
pub struct ImportItem {
    pub name_token: TokenIndex,
    pub alias_token: Option<TokenIndex>,
}

#[derive(Debug, Clone, Copy)]
pub struct TypeDecl {
    pub type_token: TokenIndex,
    pub name_token: TokenIndex,
    pub gparams_start: u32,
    pub gparams_end: u32,
    pub target_type: NodeIndex,
    pub semi_token: TokenIndex,
    pub exported: bool,
    pub is_new: bool,
}

#[derive(Debug, Clone, Copy)]
pub struct ExportListDecl {
    pub export_token: TokenIndex,
    pub names_start: u32,
    pub names_end: u32,
}

#[derive(Debug, Clone, Copy)]
pub struct EnumDecl {
    pub enum_token: TokenIndex,
    pub name_token: TokenIndex,
    pub variants_start: u32,
    pub variants_end: u32,
    pub exported: bool,
}

#[derive(Debug, Clone, Copy)]
pub struct StructDecl {
    pub struct_token: TokenIndex,
    pub name_token: TokenIndex,
    pub gparams_start: u32,
    pub gparams_end: u32,
    pub fields_start: u32,
    pub fields_end: u32,
    pub exported: bool,
}

#[derive(Debug, Clone, Copy)]
pub struct StructField {
    pub name_token: TokenIndex,
    pub type_node: NodeIndex,
}

#[derive(Debug, Clone, Copy)]
pub struct ContractDecl {
    pub contract_token: TokenIndex,
    pub name_token: TokenIndex,
    pub circuits_start: u32,
    pub circuits_end: u32,
    pub rbrace_token: TokenIndex,
    pub exported: bool,
}

#[derive(Debug, Clone, Copy)]
pub struct ContractCircuit {
    pub circuit_token: TokenIndex,
    pub name_token: TokenIndex,
    pub params_start: u32,
    pub params_end: u32,
    pub ret_type: NodeIndex,
    pub pure: bool,
}

#[derive(Debug, Clone, Copy)]
pub struct ContractImplementsDecl {
    pub contract_token: TokenIndex,
    pub type_node: NodeIndex,
    pub semi_token: TokenIndex,
}

#[derive(Debug, Clone, Copy)]
pub struct IfStmt {
    pub if_token: TokenIndex,
    pub cond: NodeIndex,
    pub then_branch: NodeIndex,
    pub else_branch: Option<NodeIndex>,
}

#[derive(Debug, Clone, Copy)]
pub struct ForRangeStmt {
    pub for_token: TokenIndex,
    pub name_token: TokenIndex,
    pub start: NodeIndex,
    pub end: NodeIndex,
    pub body: NodeIndex,
}

#[derive(Debug, Clone, Copy)]
pub struct ForEachStmt {
    pub for_token: TokenIndex,
    pub name_token: TokenIndex,
    pub iter: NodeIndex,
    pub body: NodeIndex,
}

#[derive(Debug, Clone, Copy)]
pub struct StructLitExpr {
    pub lbrace_token: TokenIndex,
    pub rbrace_token: TokenIndex,
    pub type_node: NodeIndex,
    pub fields_start: u32,
    pub fields_end: u32,
}

#[derive(Debug, Clone, Copy)]
pub struct StructLitField {
    pub name_token: TokenIndex,
    pub value: NodeIndex,
}

#[derive(Debug, Clone, Copy)]
pub struct LedgerDecl {
    pub ledger_token: TokenIndex,
    pub name_token: TokenIndex,
    pub type_node: NodeIndex,
    pub exported: bool,
    pub sealed: bool,
}

#[derive(Debug, Clone, Copy)]
pub struct WitnessDecl {
    pub witness_token: TokenIndex,
    pub name_token: TokenIndex,
    pub gparams_start: u32,
    pub gparams_end: u32,
    pub params_start: u32,
    pub params_end: u32,
    pub ret_type: NodeIndex,
    pub exported: bool,
}

#[derive(Debug, Clone, Copy)]
pub struct ConstructorDecl {
    pub constructor_token: TokenIndex,
    pub params_start: u32,
    pub params_end: u32,
    pub body: NodeIndex,
}

#[derive(Debug, Clone, Copy)]
pub struct CircuitDecl {
    pub circuit_token: TokenIndex,
    pub name_token: TokenIndex,
    pub gparams_start: u32,
    pub gparams_end: u32,
    pub params_start: u32,
    pub params_end: u32,
    pub ret_type: NodeIndex,
    pub body: NodeIndex,
    pub exported: bool,
    pub pure: bool,
}

#[derive(Debug, Clone, Copy)]
pub struct IndexExpr {
    pub lbracket_token: TokenIndex,
    pub rbracket_token: TokenIndex,
    pub base: NodeIndex,
    pub index: NodeIndex,
}

#[derive(Debug, Clone, Copy)]
pub struct Param {
    pub name_token: TokenIndex,
    pub type_node: NodeIndex,
}

#[derive(Debug, Clone, Copy)]
pub struct ConstStmt {
    pub const_token: TokenIndex,
    pub pat: NodeIndex,
    pub ty: Option<NodeIndex>,
    pub init: NodeIndex,
    pub semi_token: TokenIndex,
}

#[derive(Debug, Clone, Copy)]
pub struct PatStructField {
    pub name_token: TokenIndex,
    pub pat: Option<NodeIndex>,
}

#[derive(Debug, Clone, Copy)]
pub struct BytesLitExpr {
    pub bytes_token: TokenIndex,
    pub rbracket_token: TokenIndex,
    pub elems_start: u32,
    pub elems_end: u32,
}

#[derive(Debug, Clone, Copy)]
pub struct ArrowExpr {
    pub arrow_token: TokenIndex,
    pub lparen_token: TokenIndex,
    pub params_start: u32,
    pub params_end: u32,
    pub ret_type: Option<NodeIndex>,
    pub body: NodeIndex,
}

#[derive(Debug, Clone, Copy)]
pub struct AssignStmt {
    pub eq_token: TokenIndex,
    pub lhs: NodeIndex,
    pub rhs: NodeIndex,
    pub semi_token: TokenIndex,
}

#[derive(Debug, Clone, Copy)]
pub struct CallExpr {
    pub lparen_token: TokenIndex,
    pub rparen_token: TokenIndex,
    pub callee: NodeIndex,
    pub args_start: u32,
    pub args_end: u32,
}

#[derive(Debug, Clone, Copy)]
pub struct GenericCallExpr {
    pub lparen_token: TokenIndex,
    pub rparen_token: TokenIndex,
    pub callee: NodeIndex,
    pub targs_start: u32,
    pub targs_end: u32,
    pub args_start: u32,
    pub args_end: u32,
}

#[derive(Debug, Clone, Copy)]
pub struct TernaryExpr {
    pub question_token: TokenIndex,
    pub cond: NodeIndex,
    pub then_branch: NodeIndex,
    pub else_branch: NodeIndex,
}

#[derive(Debug, Clone, Copy)]
pub struct AssertExpr {
    pub assert_token: TokenIndex,
    pub cond: NodeIndex,
    pub msg: NodeIndex,
    pub rparen_token: TokenIndex,
}

/// Flat Structure-of-Arrays AST inspired by Zig's `std.zig.Ast`.
#[derive(Debug)]
pub struct Ast {
    pub tokens: Soa<Token>,
    pub comments: Soa<Comment>,
    pub nodes: Soa<Node>,
    pub extra_data: Vec<u32>,
}

impl Ast {
    pub fn new(tokens: Soa<Token>, comments: Soa<Comment>) -> Self {
        Self {
            tokens,
            comments,
            nodes: Soa::new(),
            extra_data: Vec::new(),
        }
    }

    pub fn push_node(&mut self, tag: NodeTag, main_token: TokenIndex, data: NodeData) -> NodeIndex {
        let idx = NodeIndex(self.nodes.len() as u32);
        self.nodes.push(Node {
            tag,
            main_token,
            data,
        });
        idx
    }

    pub fn push_extra(&mut self, value: u32) -> u32 {
        let idx = self.extra_data.len() as u32;
        self.extra_data.push(value);
        idx
    }

    pub fn push_extra_slice(&mut self, values: &[u32]) -> (u32, u32) {
        let start = self.extra_data.len() as u32;
        self.extra_data.extend_from_slice(values);
        let end = self.extra_data.len() as u32;
        (start, end)
    }

    #[inline]
    pub fn token_tag(&self, idx: TokenIndex) -> TokenTag {
        self.tokens.tag()[idx.as_usize()]
    }

    #[inline]
    pub fn token_span(&self, idx: TokenIndex) -> Span {
        self.tokens.span()[idx.as_usize()]
    }

    #[inline]
    pub fn token_text<'a>(&self, idx: TokenIndex, source: &'a str) -> &'a str {
        self.token_span(idx).slice(source)
    }

    #[inline]
    pub fn node_tag(&self, idx: NodeIndex) -> NodeTag {
        self.nodes.tag()[idx.as_usize()]
    }

    #[inline]
    pub fn node_main_token(&self, idx: NodeIndex) -> TokenIndex {
        self.nodes.main_token()[idx.as_usize()]
    }

    #[inline]
    pub fn node_data(&self, idx: NodeIndex) -> NodeData {
        self.nodes.data()[idx.as_usize()]
    }

    pub fn extra_nodes(&self, start: u32, end: u32) -> impl Iterator<Item = NodeIndex> + '_ {
        self.extra_data[start as usize..end as usize]
            .iter()
            .copied()
            .map(NodeIndex)
    }

    pub fn extra_tokens(&self, start: u32, end: u32) -> impl Iterator<Item = TokenIndex> + '_ {
        self.extra_data[start as usize..end as usize]
            .iter()
            .copied()
            .map(TokenIndex)
    }

    pub fn root_decls(&self) -> impl Iterator<Item = NodeIndex> + '_ {
        debug_assert_eq!(self.node_tag(NodeIndex::ROOT), NodeTag::Root);
        let data = self.node_data(NodeIndex::ROOT);
        self.extra_nodes(data.lhs, data.rhs)
    }

    pub fn pragma_decl(&self, node: NodeIndex) -> PragmaDecl {
        debug_assert_eq!(self.node_tag(node), NodeTag::PragmaDecl);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        PragmaDecl {
            pragma_token: self.node_main_token(node),
            name_token: TokenIndex(self.extra_data[base]),
            expr: NodeIndex(self.extra_data[base + 1]),
            semi_token: TokenIndex(data.rhs),
        }
    }

    pub fn include_decl(&self, node: NodeIndex) -> IncludeDecl {
        debug_assert_eq!(self.node_tag(node), NodeTag::IncludeDecl);
        let data = self.node_data(node);
        IncludeDecl {
            include_token: self.node_main_token(node),
            path_token: TokenIndex(data.lhs),
            semi_token: TokenIndex(data.rhs),
        }
    }

    pub fn generic_param(&self, node: NodeIndex) -> GenericParam {
        debug_assert_eq!(self.node_tag(node), NodeTag::GenericParam);
        let data = self.node_data(node);
        let hash_tok = TokenIndex(data.rhs);
        GenericParam {
            name_token: self.node_main_token(node),
            is_nat: data.lhs != 0,
            hash_token: hash_tok.is_some().then_some(hash_tok),
        }
    }

    pub fn module_decl(&self, node: NodeIndex) -> ModuleDecl {
        debug_assert_eq!(self.node_tag(node), NodeTag::ModuleDecl);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        ModuleDecl {
            module_token: self.node_main_token(node),
            name_token: TokenIndex(self.extra_data[base]),
            gparams_start: self.extra_data[base + 1],
            gparams_end: self.extra_data[base + 2],
            decls_start: self.extra_data[base + 3],
            decls_end: self.extra_data[base + 4],
            rbrace_token: TokenIndex(self.extra_data[base + 5]),
            exported: (data.rhs & decl_flags::EXPORT) != 0,
        }
    }

    pub fn import_decl(&self, node: NodeIndex) -> ImportDecl {
        debug_assert_eq!(self.node_tag(node), NodeTag::ImportDecl);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        let prefix = TokenIndex(self.extra_data[base + 3]);
        ImportDecl {
            import_token: self.node_main_token(node),
            name_token: TokenIndex(self.extra_data[base]),
            gargs_start: self.extra_data[base + 1],
            gargs_end: self.extra_data[base + 2],
            prefix_token: prefix.is_some().then_some(prefix),
            items_start: self.extra_data[base + 4],
            items_end: self.extra_data[base + 5],
            semi_token: TokenIndex(data.rhs),
        }
    }

    pub fn import_item(&self, node: NodeIndex) -> ImportItem {
        debug_assert_eq!(self.node_tag(node), NodeTag::ImportItem);
        let data = self.node_data(node);
        let alias = TokenIndex(data.lhs);
        ImportItem {
            name_token: self.node_main_token(node),
            alias_token: alias.is_some().then_some(alias),
        }
    }

    pub fn type_decl(&self, node: NodeIndex) -> TypeDecl {
        debug_assert_eq!(self.node_tag(node), NodeTag::TypeDecl);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        TypeDecl {
            type_token: self.node_main_token(node),
            name_token: TokenIndex(self.extra_data[base]),
            gparams_start: self.extra_data[base + 1],
            gparams_end: self.extra_data[base + 2],
            target_type: NodeIndex(self.extra_data[base + 3]),
            semi_token: TokenIndex(self.extra_data[base + 4]),
            exported: (data.rhs & decl_flags::EXPORT) != 0,
            is_new: (data.rhs & decl_flags::NEW_TYPE) != 0,
        }
    }

    pub fn export_list_decl(&self, node: NodeIndex) -> ExportListDecl {
        debug_assert_eq!(self.node_tag(node), NodeTag::ExportListDecl);
        let data = self.node_data(node);
        ExportListDecl {
            export_token: self.node_main_token(node),
            names_start: data.lhs,
            names_end: data.rhs,
        }
    }

    pub fn enum_decl(&self, node: NodeIndex) -> EnumDecl {
        debug_assert_eq!(self.node_tag(node), NodeTag::EnumDecl);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        EnumDecl {
            enum_token: self.node_main_token(node),
            name_token: TokenIndex(self.extra_data[base]),
            variants_start: self.extra_data[base + 1],
            variants_end: self.extra_data[base + 2],
            exported: (data.rhs & decl_flags::EXPORT) != 0,
        }
    }

    pub fn struct_decl(&self, node: NodeIndex) -> StructDecl {
        debug_assert_eq!(self.node_tag(node), NodeTag::StructDecl);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        StructDecl {
            struct_token: self.node_main_token(node),
            name_token: TokenIndex(self.extra_data[base]),
            gparams_start: self.extra_data[base + 1],
            gparams_end: self.extra_data[base + 2],
            fields_start: self.extra_data[base + 3],
            fields_end: self.extra_data[base + 4],
            exported: (data.rhs & decl_flags::EXPORT) != 0,
        }
    }

    pub fn struct_field(&self, node: NodeIndex) -> StructField {
        debug_assert_eq!(self.node_tag(node), NodeTag::StructField);
        let data = self.node_data(node);
        StructField {
            name_token: self.node_main_token(node),
            type_node: NodeIndex(data.lhs),
        }
    }

    pub fn contract_decl(&self, node: NodeIndex) -> ContractDecl {
        debug_assert_eq!(self.node_tag(node), NodeTag::ContractDecl);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        ContractDecl {
            contract_token: self.node_main_token(node),
            name_token: TokenIndex(self.extra_data[base]),
            circuits_start: self.extra_data[base + 1],
            circuits_end: self.extra_data[base + 2],
            rbrace_token: TokenIndex(self.extra_data[base + 3]),
            exported: (data.rhs & decl_flags::EXPORT) != 0,
        }
    }

    pub fn contract_circuit(&self, node: NodeIndex) -> ContractCircuit {
        debug_assert_eq!(self.node_tag(node), NodeTag::ContractCircuit);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        ContractCircuit {
            circuit_token: self.node_main_token(node),
            name_token: TokenIndex(self.extra_data[base]),
            params_start: self.extra_data[base + 1],
            params_end: self.extra_data[base + 2],
            ret_type: NodeIndex(self.extra_data[base + 3]),
            pure: (data.rhs & decl_flags::PURE) != 0,
        }
    }

    pub fn contract_implements_decl(&self, node: NodeIndex) -> ContractImplementsDecl {
        debug_assert_eq!(self.node_tag(node), NodeTag::ContractImplementsDecl);
        let data = self.node_data(node);
        ContractImplementsDecl {
            contract_token: self.node_main_token(node),
            type_node: NodeIndex(data.lhs),
            semi_token: TokenIndex(data.rhs),
        }
    }

    pub fn if_stmt(&self, node: NodeIndex) -> IfStmt {
        debug_assert_eq!(self.node_tag(node), NodeTag::IfStmt);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        IfStmt {
            if_token: self.node_main_token(node),
            cond: NodeIndex(self.extra_data[base]),
            then_branch: NodeIndex(self.extra_data[base + 1]),
            else_branch: NodeIndex(self.extra_data[base + 2]).into_option(),
        }
    }

    pub fn for_range_stmt(&self, node: NodeIndex) -> ForRangeStmt {
        debug_assert_eq!(self.node_tag(node), NodeTag::ForRangeStmt);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        ForRangeStmt {
            for_token: self.node_main_token(node),
            name_token: TokenIndex(self.extra_data[base]),
            start: NodeIndex(self.extra_data[base + 1]),
            end: NodeIndex(self.extra_data[base + 2]),
            body: NodeIndex(self.extra_data[base + 3]),
        }
    }

    pub fn for_each_stmt(&self, node: NodeIndex) -> ForEachStmt {
        debug_assert_eq!(self.node_tag(node), NodeTag::ForEachStmt);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        ForEachStmt {
            for_token: self.node_main_token(node),
            name_token: TokenIndex(self.extra_data[base]),
            iter: NodeIndex(self.extra_data[base + 1]),
            body: NodeIndex(self.extra_data[base + 2]),
        }
    }

    pub fn struct_lit_expr(&self, node: NodeIndex) -> StructLitExpr {
        debug_assert_eq!(self.node_tag(node), NodeTag::StructLitExpr);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        StructLitExpr {
            lbrace_token: self.node_main_token(node),
            rbrace_token: TokenIndex(data.rhs),
            type_node: NodeIndex(self.extra_data[base]),
            fields_start: self.extra_data[base + 1],
            fields_end: self.extra_data[base + 2],
        }
    }

    pub fn struct_lit_field(&self, node: NodeIndex) -> StructLitField {
        debug_assert_eq!(self.node_tag(node), NodeTag::StructLitField);
        let data = self.node_data(node);
        StructLitField {
            name_token: self.node_main_token(node),
            value: NodeIndex(data.lhs),
        }
    }

    pub fn ledger_decl(&self, node: NodeIndex) -> LedgerDecl {
        debug_assert_eq!(self.node_tag(node), NodeTag::LedgerDecl);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        LedgerDecl {
            ledger_token: self.node_main_token(node),
            name_token: TokenIndex(self.extra_data[base]),
            type_node: NodeIndex(self.extra_data[base + 1]),
            exported: (data.rhs & decl_flags::EXPORT) != 0,
            sealed: (data.rhs & decl_flags::SEALED) != 0,
        }
    }

    pub fn witness_decl(&self, node: NodeIndex) -> WitnessDecl {
        debug_assert_eq!(self.node_tag(node), NodeTag::WitnessDecl);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        WitnessDecl {
            witness_token: self.node_main_token(node),
            name_token: TokenIndex(self.extra_data[base]),
            gparams_start: self.extra_data[base + 1],
            gparams_end: self.extra_data[base + 2],
            params_start: self.extra_data[base + 3],
            params_end: self.extra_data[base + 4],
            ret_type: NodeIndex(self.extra_data[base + 5]),
            exported: (data.rhs & decl_flags::EXPORT) != 0,
        }
    }

    pub fn constructor_decl(&self, node: NodeIndex) -> ConstructorDecl {
        debug_assert_eq!(self.node_tag(node), NodeTag::ConstructorDecl);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        ConstructorDecl {
            constructor_token: self.node_main_token(node),
            params_start: self.extra_data[base],
            params_end: self.extra_data[base + 1],
            body: NodeIndex(self.extra_data[base + 2]),
        }
    }

    pub fn circuit_decl(&self, node: NodeIndex) -> CircuitDecl {
        debug_assert_eq!(self.node_tag(node), NodeTag::CircuitDecl);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        CircuitDecl {
            circuit_token: self.node_main_token(node),
            name_token: TokenIndex(self.extra_data[base]),
            gparams_start: self.extra_data[base + 1],
            gparams_end: self.extra_data[base + 2],
            params_start: self.extra_data[base + 3],
            params_end: self.extra_data[base + 4],
            ret_type: NodeIndex(self.extra_data[base + 5]),
            body: NodeIndex(self.extra_data[base + 6]),
            exported: (data.rhs & decl_flags::EXPORT) != 0,
            pure: (data.rhs & decl_flags::PURE) != 0,
        }
    }

    pub fn index_expr(&self, node: NodeIndex) -> IndexExpr {
        debug_assert_eq!(self.node_tag(node), NodeTag::IndexExpr);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        IndexExpr {
            lbracket_token: self.node_main_token(node),
            rbracket_token: TokenIndex(data.rhs),
            base: NodeIndex(self.extra_data[base]),
            index: NodeIndex(self.extra_data[base + 1]),
        }
    }

    pub fn param(&self, node: NodeIndex) -> Param {
        debug_assert_eq!(self.node_tag(node), NodeTag::Param);
        let data = self.node_data(node);
        Param {
            name_token: self.node_main_token(node),
            type_node: NodeIndex(data.lhs),
        }
    }

    pub fn const_stmt(&self, node: NodeIndex) -> ConstStmt {
        debug_assert_eq!(self.node_tag(node), NodeTag::ConstStmt);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        ConstStmt {
            const_token: self.node_main_token(node),
            pat: NodeIndex(self.extra_data[base]),
            ty: NodeIndex(self.extra_data[base + 1]).into_option(),
            init: NodeIndex(self.extra_data[base + 2]),
            semi_token: TokenIndex(data.rhs),
        }
    }

    pub fn pat_struct_field(&self, node: NodeIndex) -> PatStructField {
        debug_assert_eq!(self.node_tag(node), NodeTag::PatStructField);
        let data = self.node_data(node);
        PatStructField {
            name_token: self.node_main_token(node),
            pat: NodeIndex(data.lhs).into_option(),
        }
    }

    pub fn bytes_lit_expr(&self, node: NodeIndex) -> BytesLitExpr {
        debug_assert_eq!(self.node_tag(node), NodeTag::BytesLitExpr);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        BytesLitExpr {
            bytes_token: self.node_main_token(node),
            rbracket_token: TokenIndex(data.rhs),
            elems_start: self.extra_data[base],
            elems_end: self.extra_data[base + 1],
        }
    }

    pub fn arrow_expr(&self, node: NodeIndex) -> ArrowExpr {
        debug_assert_eq!(self.node_tag(node), NodeTag::ArrowExpr);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        ArrowExpr {
            arrow_token: self.node_main_token(node),
            lparen_token: TokenIndex(data.rhs),
            params_start: self.extra_data[base],
            params_end: self.extra_data[base + 1],
            ret_type: NodeIndex(self.extra_data[base + 2]).into_option(),
            body: NodeIndex(self.extra_data[base + 3]),
        }
    }

    pub fn assign_stmt(&self, node: NodeIndex) -> AssignStmt {
        debug_assert_eq!(self.node_tag(node), NodeTag::AssignStmt);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        AssignStmt {
            eq_token: self.node_main_token(node),
            lhs: NodeIndex(self.extra_data[base]),
            rhs: NodeIndex(self.extra_data[base + 1]),
            semi_token: TokenIndex(data.rhs),
        }
    }

    pub fn call_expr(&self, node: NodeIndex) -> CallExpr {
        debug_assert_eq!(self.node_tag(node), NodeTag::CallExpr);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        CallExpr {
            lparen_token: self.node_main_token(node),
            rparen_token: TokenIndex(data.rhs),
            callee: NodeIndex(self.extra_data[base]),
            args_start: self.extra_data[base + 1],
            args_end: self.extra_data[base + 2],
        }
    }

    pub fn generic_call_expr(&self, node: NodeIndex) -> GenericCallExpr {
        debug_assert_eq!(self.node_tag(node), NodeTag::GenericCallExpr);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        GenericCallExpr {
            lparen_token: self.node_main_token(node),
            rparen_token: TokenIndex(data.rhs),
            callee: NodeIndex(self.extra_data[base]),
            targs_start: self.extra_data[base + 1],
            targs_end: self.extra_data[base + 2],
            args_start: self.extra_data[base + 3],
            args_end: self.extra_data[base + 4],
        }
    }

    pub fn ternary_expr(&self, node: NodeIndex) -> TernaryExpr {
        debug_assert_eq!(self.node_tag(node), NodeTag::TernaryExpr);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        TernaryExpr {
            question_token: self.node_main_token(node),
            cond: NodeIndex(self.extra_data[base]),
            then_branch: NodeIndex(self.extra_data[base + 1]),
            else_branch: NodeIndex(self.extra_data[base + 2]),
        }
    }

    pub fn assert_expr(&self, node: NodeIndex) -> AssertExpr {
        debug_assert_eq!(self.node_tag(node), NodeTag::AssertExpr);
        let data = self.node_data(node);
        let base = data.lhs as usize;
        AssertExpr {
            assert_token: self.node_main_token(node),
            cond: NodeIndex(self.extra_data[base]),
            msg: NodeIndex(self.extra_data[base + 1]),
            rparen_token: TokenIndex(data.rhs),
        }
    }

    /// Compute a conservative source span covering an AST node.
    pub fn node_span(&self, node: NodeIndex) -> Span {
        let tag = self.node_tag(node);
        let main = self.token_span(self.node_main_token(node));
        let data = self.node_data(node);
        match tag {
            NodeTag::Root => {
                let mut iter = self.root_decls();
                let Some(first) = iter.next() else {
                    return Span::EMPTY;
                };
                let last = iter.last().unwrap_or(first);
                self.node_span(first).merge(self.node_span(last))
            }
            NodeTag::PragmaDecl => {
                let decl = self.pragma_decl(node);
                main.merge(self.token_span(decl.semi_token))
            }
            NodeTag::VersionAtom => main.merge(self.token_span(TokenIndex(data.lhs))),
            NodeTag::VersionUnary => main.merge(self.node_span(NodeIndex(data.lhs))),
            NodeTag::VersionBinary => self
                .node_span(NodeIndex(data.lhs))
                .merge(self.node_span(NodeIndex(data.rhs))),
            NodeTag::IncludeDecl => main.merge(self.token_span(TokenIndex(data.rhs))),
            NodeTag::GenericParam => {
                let gp = self.generic_param(node);
                if let Some(hash) = gp.hash_token {
                    self.token_span(hash).merge(main)
                } else {
                    main
                }
            }
            NodeTag::ModuleDecl => {
                let decl = self.module_decl(node);
                main.merge(self.token_span(decl.rbrace_token))
            }
            NodeTag::ImportDecl => {
                let decl = self.import_decl(node);
                main.merge(self.token_span(decl.semi_token))
            }
            NodeTag::ImportItem => {
                let item = self.import_item(node);
                if let Some(alias) = item.alias_token {
                    main.merge(self.token_span(alias))
                } else {
                    main
                }
            }
            NodeTag::TypeDecl => {
                let decl = self.type_decl(node);
                main.merge(self.token_span(decl.semi_token))
            }
            NodeTag::ExportListDecl => {
                let mut span = main;
                if let Some(last) = self.extra_tokens(data.lhs, data.rhs).last() {
                    span = span.merge(self.token_span(last));
                }
                span
            }
            NodeTag::EnumDecl => {
                let decl = self.enum_decl(node);
                let mut span = main.merge(self.token_span(decl.name_token));
                if let Some(last) = self
                    .extra_tokens(decl.variants_start, decl.variants_end)
                    .last()
                {
                    span = span.merge(self.token_span(last));
                }
                span
            }
            NodeTag::StructDecl => {
                let decl = self.struct_decl(node);
                let mut span = main.merge(self.token_span(decl.name_token));
                if let Some(last) = self.extra_nodes(decl.fields_start, decl.fields_end).last() {
                    span = span.merge(self.node_span(last));
                }
                span
            }
            NodeTag::StructField | NodeTag::StructLitField => {
                main.merge(self.node_span(NodeIndex(data.lhs)))
            }
            NodeTag::ContractDecl => {
                let decl = self.contract_decl(node);
                main.merge(self.token_span(decl.rbrace_token))
            }
            NodeTag::ContractCircuit => {
                let cc = self.contract_circuit(node);
                main.merge(self.node_span(cc.ret_type))
            }
            NodeTag::ContractImplementsDecl => main.merge(self.token_span(TokenIndex(data.rhs))),
            NodeTag::Param => {
                if let Some(ty) = NodeIndex(data.lhs).into_option() {
                    main.merge(self.node_span(ty))
                } else {
                    main
                }
            }
            NodeTag::LedgerDecl => {
                let decl = self.ledger_decl(node);
                main.merge(self.node_span(decl.type_node))
            }
            NodeTag::WitnessDecl => {
                let decl = self.witness_decl(node);
                main.merge(self.node_span(decl.ret_type))
            }
            NodeTag::ConstructorDecl => {
                let decl = self.constructor_decl(node);
                main.merge(self.node_span(decl.body))
            }
            NodeTag::CircuitDecl => {
                let decl = self.circuit_decl(node);
                main.merge(self.node_span(decl.body))
            }
            NodeTag::TypeNamed
            | NodeTag::TypeNat
            | NodeTag::TypeString
            | NodeTag::PatIdent
            | NodeTag::IdentExpr
            | NodeTag::IntLitExpr
            | NodeTag::BoolLitExpr
            | NodeTag::StringLitExpr => main,
            NodeTag::PatTuple | NodeTag::PatStruct => {
                let mut span = main;
                for item in self.extra_nodes(data.lhs, data.rhs) {
                    if item.is_some() {
                        span = span.merge(self.node_span(item));
                    }
                }
                span
            }
            NodeTag::PatStructField => {
                if let Some(pat) = NodeIndex(data.lhs).into_option() {
                    main.merge(self.node_span(pat))
                } else {
                    main
                }
            }
            NodeTag::TypeRange => self
                .node_span(NodeIndex(data.lhs))
                .merge(self.node_span(NodeIndex(data.rhs))),
            NodeTag::TypeGeneric | NodeTag::TypeTuple | NodeTag::TupleExpr | NodeTag::Block => {
                let mut span = main;
                if let Some(last) = self.extra_nodes(data.lhs, data.rhs).last() {
                    span = span.merge(self.node_span(last));
                }
                span
            }
            NodeTag::IfStmt => {
                let stmt = self.if_stmt(node);
                let end = stmt.else_branch.unwrap_or(stmt.then_branch);
                main.merge(self.node_span(end))
            }
            NodeTag::ForRangeStmt => {
                let stmt = self.for_range_stmt(node);
                main.merge(self.node_span(stmt.body))
            }
            NodeTag::ForEachStmt => {
                let stmt = self.for_each_stmt(node);
                main.merge(self.node_span(stmt.body))
            }
            NodeTag::ConstStmt => {
                let stmt = self.const_stmt(node);
                main.merge(self.token_span(stmt.semi_token))
            }
            NodeTag::AssignStmt => {
                let stmt = self.assign_stmt(node);
                self.node_span(stmt.lhs)
                    .merge(self.token_span(stmt.semi_token))
            }
            NodeTag::ExprStmt => self
                .node_span(NodeIndex(data.lhs))
                .merge(self.token_span(TokenIndex(data.rhs))),
            NodeTag::ReturnStmt => {
                let mut span = main;
                if let Some(expr) = NodeIndex(data.lhs).into_option() {
                    span = span.merge(self.node_span(expr));
                }
                span.merge(self.token_span(TokenIndex(data.rhs)))
            }
            NodeTag::MemberExpr => self
                .node_span(NodeIndex(data.lhs))
                .merge(self.token_span(TokenIndex(data.rhs))),
            NodeTag::IndexExpr => {
                let idx = self.index_expr(node);
                self.node_span(idx.base)
                    .merge(self.token_span(idx.rbracket_token))
            }
            NodeTag::CallExpr => {
                let call = self.call_expr(node);
                self.node_span(call.callee)
                    .merge(self.token_span(call.rparen_token))
            }
            NodeTag::GenericCallExpr => {
                let call = self.generic_call_expr(node);
                self.node_span(call.callee)
                    .merge(self.token_span(call.rparen_token))
            }
            NodeTag::UnaryExpr => main.merge(self.node_span(NodeIndex(data.lhs))),
            NodeTag::BinaryExpr => self
                .node_span(NodeIndex(data.lhs))
                .merge(self.node_span(NodeIndex(data.rhs))),
            NodeTag::TernaryExpr => {
                let t = self.ternary_expr(node);
                self.node_span(t.cond).merge(self.node_span(t.else_branch))
            }
            NodeTag::CastExpr => self
                .node_span(NodeIndex(data.lhs))
                .merge(self.node_span(NodeIndex(data.rhs))),
            NodeTag::DefaultExpr => main.merge(self.token_span(TokenIndex(data.rhs))),
            NodeTag::AssertExpr => {
                let a = self.assert_expr(node);
                main.merge(self.token_span(a.rparen_token))
            }
            NodeTag::DiscloseExpr | NodeTag::EmitExpr => {
                main.merge(self.token_span(TokenIndex(data.rhs)))
            }
            NodeTag::StructLitExpr => {
                let lit = self.struct_lit_expr(node);
                self.node_span(lit.type_node)
                    .merge(self.token_span(lit.rbrace_token))
            }
            NodeTag::SpreadExpr => main.merge(self.node_span(NodeIndex(data.lhs))),
            NodeTag::BytesLitExpr => main.merge(self.token_span(TokenIndex(data.rhs))),
            NodeTag::ArrowExpr => {
                let arrow = self.arrow_expr(node);
                self.token_span(arrow.lparen_token)
                    .merge(self.node_span(arrow.body))
            }
        }
    }

    /// Render a deterministic, human-readable AST tree dump (useful for snapshot tests).
    pub fn dump(&self, source: &str) -> String {
        let mut out = String::new();
        self.dump_node(NodeIndex::ROOT, source, 0, &mut out);
        out
    }

    fn dump_node(&self, node: NodeIndex, source: &str, indent: usize, out: &mut String) {
        let pad = "  ".repeat(indent);
        let tag = self.node_tag(node);
        let data = self.node_data(node);
        match tag {
            NodeTag::Root => {
                writeln!(out, "{pad}Program").unwrap();
                for child in self.root_decls() {
                    self.dump_node(child, source, indent + 1, out);
                }
            }
            NodeTag::PragmaDecl => {
                let decl = self.pragma_decl(node);
                writeln!(
                    out,
                    "{pad}PragmaDecl {}",
                    self.token_text(decl.name_token, source)
                )
                .unwrap();
                self.dump_node(decl.expr, source, indent + 1, out);
            }
            NodeTag::VersionAtom => {
                let span = self.node_span(node);
                writeln!(out, "{pad}VersionAtom {}", span.slice(source)).unwrap();
            }
            NodeTag::VersionUnary => {
                writeln!(
                    out,
                    "{pad}VersionUnary {}",
                    self.token_text(self.node_main_token(node), source)
                )
                .unwrap();
                self.dump_node(NodeIndex(data.lhs), source, indent + 1, out);
            }
            NodeTag::VersionBinary => {
                writeln!(
                    out,
                    "{pad}VersionBinary {}",
                    self.token_text(self.node_main_token(node), source)
                )
                .unwrap();
                self.dump_node(NodeIndex(data.lhs), source, indent + 1, out);
                self.dump_node(NodeIndex(data.rhs), source, indent + 1, out);
            }
            NodeTag::IncludeDecl => {
                let decl = self.include_decl(node);
                writeln!(
                    out,
                    "{pad}IncludeDecl {}",
                    self.token_text(decl.path_token, source)
                )
                .unwrap();
            }
            NodeTag::GenericParam => {
                let gp = self.generic_param(node);
                let prefix = if gp.is_nat { "#" } else { "" };
                writeln!(
                    out,
                    "{pad}GenericParam {prefix}{}",
                    self.token_text(gp.name_token, source)
                )
                .unwrap();
            }
            NodeTag::ModuleDecl => {
                let decl = self.module_decl(node);
                let mods_str = if decl.exported { "[export] " } else { "" };
                writeln!(
                    out,
                    "{pad}ModuleDecl {mods_str}{}",
                    self.token_text(decl.name_token, source)
                )
                .unwrap();
                for gp in self.extra_nodes(decl.gparams_start, decl.gparams_end) {
                    self.dump_node(gp, source, indent + 1, out);
                }
                for child in self.extra_nodes(decl.decls_start, decl.decls_end) {
                    self.dump_node(child, source, indent + 1, out);
                }
            }
            NodeTag::ImportDecl => {
                let decl = self.import_decl(node);
                let mut suffix = String::new();
                if let Some(prefix) = decl.prefix_token {
                    write!(suffix, " prefix {}", self.token_text(prefix, source)).unwrap();
                }
                writeln!(
                    out,
                    "{pad}ImportDecl {}{suffix}",
                    self.token_text(decl.name_token, source)
                )
                .unwrap();
                for item in self.extra_nodes(decl.items_start, decl.items_end) {
                    self.dump_node(item, source, indent + 1, out);
                }
                for garg in self.extra_nodes(decl.gargs_start, decl.gargs_end) {
                    self.dump_node(garg, source, indent + 1, out);
                }
            }
            NodeTag::ImportItem => {
                let item = self.import_item(node);
                if let Some(alias) = item.alias_token {
                    writeln!(
                        out,
                        "{pad}ImportItem {} as {}",
                        self.token_text(item.name_token, source),
                        self.token_text(alias, source)
                    )
                    .unwrap();
                } else {
                    writeln!(
                        out,
                        "{pad}ImportItem {}",
                        self.token_text(item.name_token, source)
                    )
                    .unwrap();
                }
            }
            NodeTag::TypeDecl => {
                let decl = self.type_decl(node);
                let mut mods = Vec::new();
                if decl.exported {
                    mods.push("export");
                }
                if decl.is_new {
                    mods.push("new");
                }
                let mods_str = if mods.is_empty() {
                    String::new()
                } else {
                    format!("[{}] ", mods.join(" "))
                };
                writeln!(
                    out,
                    "{pad}TypeDecl {mods_str}{}",
                    self.token_text(decl.name_token, source)
                )
                .unwrap();
                for gp in self.extra_nodes(decl.gparams_start, decl.gparams_end) {
                    self.dump_node(gp, source, indent + 1, out);
                }
                self.dump_node(decl.target_type, source, indent + 1, out);
            }
            NodeTag::ExportListDecl => {
                let decl = self.export_list_decl(node);
                let names: Vec<_> = self
                    .extra_tokens(decl.names_start, decl.names_end)
                    .map(|t| self.token_text(t, source))
                    .collect();
                writeln!(out, "{pad}ExportList {{ {} }}", names.join(", ")).unwrap();
            }
            NodeTag::EnumDecl => {
                let decl = self.enum_decl(node);
                let mods_str = if decl.exported { "[export] " } else { "" };
                let variants: Vec<_> = self
                    .extra_tokens(decl.variants_start, decl.variants_end)
                    .map(|t| self.token_text(t, source))
                    .collect();
                writeln!(
                    out,
                    "{pad}EnumDecl {mods_str}{} {{ {} }}",
                    self.token_text(decl.name_token, source),
                    variants.join(", ")
                )
                .unwrap();
            }
            NodeTag::StructDecl => {
                let decl = self.struct_decl(node);
                let mods_str = if decl.exported { "[export] " } else { "" };
                writeln!(
                    out,
                    "{pad}StructDecl {mods_str}{}",
                    self.token_text(decl.name_token, source)
                )
                .unwrap();
                for field in self.extra_nodes(decl.fields_start, decl.fields_end) {
                    self.dump_node(field, source, indent + 1, out);
                }
            }
            NodeTag::StructField => {
                let field = self.struct_field(node);
                writeln!(
                    out,
                    "{pad}StructField {}",
                    self.token_text(field.name_token, source)
                )
                .unwrap();
                self.dump_node(field.type_node, source, indent + 1, out);
            }
            NodeTag::ContractDecl => {
                let decl = self.contract_decl(node);
                let mods_str = if decl.exported { "[export] " } else { "" };
                writeln!(
                    out,
                    "{pad}ContractDecl {mods_str}{}",
                    self.token_text(decl.name_token, source)
                )
                .unwrap();
                for cc in self.extra_nodes(decl.circuits_start, decl.circuits_end) {
                    self.dump_node(cc, source, indent + 1, out);
                }
            }
            NodeTag::ContractCircuit => {
                let cc = self.contract_circuit(node);
                let pure_str = if cc.pure { "[pure] " } else { "" };
                writeln!(
                    out,
                    "{pad}ContractCircuit {pure_str}{}",
                    self.token_text(cc.name_token, source)
                )
                .unwrap();
                for p in self.extra_nodes(cc.params_start, cc.params_end) {
                    self.dump_node(p, source, indent + 1, out);
                }
                self.dump_node(cc.ret_type, source, indent + 1, out);
            }
            NodeTag::ContractImplementsDecl => {
                let decl = self.contract_implements_decl(node);
                writeln!(out, "{pad}ContractImplementsDecl").unwrap();
                self.dump_node(decl.type_node, source, indent + 1, out);
            }
            NodeTag::LedgerDecl => {
                let decl = self.ledger_decl(node);
                let mut mods = Vec::new();
                if decl.exported {
                    mods.push("export");
                }
                if decl.sealed {
                    mods.push("sealed");
                }
                let mods_str = if mods.is_empty() {
                    String::new()
                } else {
                    format!("[{}] ", mods.join(" "))
                };
                writeln!(
                    out,
                    "{pad}LedgerDecl {mods_str}{}",
                    self.token_text(decl.name_token, source)
                )
                .unwrap();
                self.dump_node(decl.type_node, source, indent + 1, out);
            }
            NodeTag::WitnessDecl => {
                let decl = self.witness_decl(node);
                let mods_str = if decl.exported { "[export] " } else { "" };
                writeln!(
                    out,
                    "{pad}WitnessDecl {mods_str}{}",
                    self.token_text(decl.name_token, source)
                )
                .unwrap();
                let params: Vec<_> = self
                    .extra_nodes(decl.params_start, decl.params_end)
                    .collect();
                if !params.is_empty() {
                    writeln!(out, "{pad}  Params").unwrap();
                    for param in params {
                        self.dump_node(param, source, indent + 2, out);
                    }
                }
                writeln!(out, "{pad}  ReturnType").unwrap();
                self.dump_node(decl.ret_type, source, indent + 2, out);
            }
            NodeTag::ConstructorDecl => {
                let decl = self.constructor_decl(node);
                writeln!(out, "{pad}ConstructorDecl").unwrap();
                let params: Vec<_> = self
                    .extra_nodes(decl.params_start, decl.params_end)
                    .collect();
                if !params.is_empty() {
                    writeln!(out, "{pad}  Params").unwrap();
                    for param in params {
                        self.dump_node(param, source, indent + 2, out);
                    }
                }
                self.dump_node(decl.body, source, indent + 1, out);
            }
            NodeTag::CircuitDecl => {
                let decl = self.circuit_decl(node);
                let mut mods = Vec::new();
                if decl.exported {
                    mods.push("export");
                }
                if decl.pure {
                    mods.push("pure");
                }
                let mods_str = if mods.is_empty() {
                    String::new()
                } else {
                    format!("[{}] ", mods.join(" "))
                };
                writeln!(
                    out,
                    "{pad}CircuitDecl {mods_str}{}",
                    self.token_text(decl.name_token, source)
                )
                .unwrap();
                let params: Vec<_> = self
                    .extra_nodes(decl.params_start, decl.params_end)
                    .collect();
                if !params.is_empty() {
                    writeln!(out, "{pad}  Params").unwrap();
                    for param in params {
                        self.dump_node(param, source, indent + 2, out);
                    }
                }
                writeln!(out, "{pad}  ReturnType").unwrap();
                self.dump_node(decl.ret_type, source, indent + 2, out);
                self.dump_node(decl.body, source, indent + 1, out);
            }
            NodeTag::Param => {
                let param = self.param(node);
                writeln!(
                    out,
                    "{pad}Param {}",
                    self.token_text(param.name_token, source)
                )
                .unwrap();
                if param.type_node.is_some() {
                    self.dump_node(param.type_node, source, indent + 1, out);
                }
            }
            NodeTag::TypeNamed => {
                writeln!(
                    out,
                    "{pad}TypeNamed {}",
                    self.token_text(self.node_main_token(node), source)
                )
                .unwrap();
            }
            NodeTag::TypeGeneric => {
                writeln!(
                    out,
                    "{pad}TypeGeneric {}",
                    self.token_text(self.node_main_token(node), source)
                )
                .unwrap();
                for arg in self.extra_nodes(data.lhs, data.rhs) {
                    self.dump_node(arg, source, indent + 1, out);
                }
            }
            NodeTag::TypeNat => {
                writeln!(
                    out,
                    "{pad}TypeNat {}",
                    self.token_text(self.node_main_token(node), source)
                )
                .unwrap();
            }
            NodeTag::TypeRange => {
                writeln!(out, "{pad}TypeRange").unwrap();
                self.dump_node(NodeIndex(data.lhs), source, indent + 1, out);
                self.dump_node(NodeIndex(data.rhs), source, indent + 1, out);
            }
            NodeTag::TypeString => {
                writeln!(
                    out,
                    "{pad}TypeString {}",
                    self.token_text(self.node_main_token(node), source)
                )
                .unwrap();
            }
            NodeTag::TypeTuple => {
                writeln!(out, "{pad}TypeTuple").unwrap();
                for elem in self.extra_nodes(data.lhs, data.rhs) {
                    self.dump_node(elem, source, indent + 1, out);
                }
            }
            NodeTag::Block => {
                writeln!(out, "{pad}Block").unwrap();
                for stmt in self.extra_nodes(data.lhs, data.rhs) {
                    self.dump_node(stmt, source, indent + 1, out);
                }
            }
            NodeTag::IfStmt => {
                let stmt = self.if_stmt(node);
                writeln!(out, "{pad}IfStmt").unwrap();
                self.dump_node(stmt.cond, source, indent + 1, out);
                self.dump_node(stmt.then_branch, source, indent + 1, out);
                if let Some(else_branch) = stmt.else_branch {
                    self.dump_node(else_branch, source, indent + 1, out);
                }
            }
            NodeTag::ForRangeStmt => {
                let stmt = self.for_range_stmt(node);
                writeln!(
                    out,
                    "{pad}ForRangeStmt {}",
                    self.token_text(stmt.name_token, source)
                )
                .unwrap();
                self.dump_node(stmt.start, source, indent + 1, out);
                self.dump_node(stmt.end, source, indent + 1, out);
                self.dump_node(stmt.body, source, indent + 1, out);
            }
            NodeTag::ForEachStmt => {
                let stmt = self.for_each_stmt(node);
                writeln!(
                    out,
                    "{pad}ForEachStmt {}",
                    self.token_text(stmt.name_token, source)
                )
                .unwrap();
                self.dump_node(stmt.iter, source, indent + 1, out);
                self.dump_node(stmt.body, source, indent + 1, out);
            }
            NodeTag::ConstStmt => {
                let stmt = self.const_stmt(node);
                writeln!(out, "{pad}ConstStmt").unwrap();
                self.dump_node(stmt.pat, source, indent + 1, out);
                if let Some(ty) = stmt.ty {
                    self.dump_node(ty, source, indent + 1, out);
                }
                self.dump_node(stmt.init, source, indent + 1, out);
            }
            NodeTag::PatIdent => {
                writeln!(
                    out,
                    "{pad}PatIdent {}",
                    self.token_text(self.node_main_token(node), source)
                )
                .unwrap();
            }
            NodeTag::PatTuple => {
                writeln!(out, "{pad}PatTuple").unwrap();
                for elem in self.extra_nodes(data.lhs, data.rhs) {
                    if elem.is_some() {
                        self.dump_node(elem, source, indent + 1, out);
                    } else {
                        writeln!(out, "{pad}  _").unwrap();
                    }
                }
            }
            NodeTag::PatStruct => {
                writeln!(out, "{pad}PatStruct").unwrap();
                for field in self.extra_nodes(data.lhs, data.rhs) {
                    self.dump_node(field, source, indent + 1, out);
                }
            }
            NodeTag::PatStructField => {
                let f = self.pat_struct_field(node);
                writeln!(
                    out,
                    "{pad}PatStructField {}",
                    self.token_text(f.name_token, source)
                )
                .unwrap();
                if let Some(p) = f.pat {
                    self.dump_node(p, source, indent + 1, out);
                }
            }
            NodeTag::AssignStmt => {
                let stmt = self.assign_stmt(node);
                writeln!(
                    out,
                    "{pad}AssignStmt {}",
                    self.token_text(stmt.eq_token, source)
                )
                .unwrap();
                self.dump_node(stmt.lhs, source, indent + 1, out);
                self.dump_node(stmt.rhs, source, indent + 1, out);
            }
            NodeTag::ExprStmt => {
                writeln!(out, "{pad}ExprStmt").unwrap();
                self.dump_node(NodeIndex(data.lhs), source, indent + 1, out);
            }
            NodeTag::ReturnStmt => {
                writeln!(out, "{pad}ReturnStmt").unwrap();
                if let Some(expr) = NodeIndex(data.lhs).into_option() {
                    self.dump_node(expr, source, indent + 1, out);
                }
            }
            NodeTag::IdentExpr => {
                writeln!(
                    out,
                    "{pad}IdentExpr {}",
                    self.token_text(self.node_main_token(node), source)
                )
                .unwrap();
            }
            NodeTag::IntLitExpr => {
                writeln!(
                    out,
                    "{pad}IntLitExpr {}",
                    self.token_text(self.node_main_token(node), source)
                )
                .unwrap();
            }
            NodeTag::BoolLitExpr => {
                writeln!(
                    out,
                    "{pad}BoolLitExpr {}",
                    self.token_text(self.node_main_token(node), source)
                )
                .unwrap();
            }
            NodeTag::StringLitExpr => {
                writeln!(
                    out,
                    "{pad}StringLitExpr {}",
                    self.token_text(self.node_main_token(node), source)
                )
                .unwrap();
            }
            NodeTag::TupleExpr => {
                writeln!(out, "{pad}TupleExpr").unwrap();
                for elem in self.extra_nodes(data.lhs, data.rhs) {
                    self.dump_node(elem, source, indent + 1, out);
                }
            }
            NodeTag::MemberExpr => {
                writeln!(
                    out,
                    "{pad}MemberExpr .{}",
                    self.token_text(TokenIndex(data.rhs), source)
                )
                .unwrap();
                self.dump_node(NodeIndex(data.lhs), source, indent + 1, out);
            }
            NodeTag::IndexExpr => {
                let idx = self.index_expr(node);
                writeln!(out, "{pad}IndexExpr").unwrap();
                self.dump_node(idx.base, source, indent + 1, out);
                self.dump_node(idx.index, source, indent + 1, out);
            }
            NodeTag::CallExpr => {
                let call = self.call_expr(node);
                writeln!(out, "{pad}CallExpr").unwrap();
                self.dump_node(call.callee, source, indent + 1, out);
                for arg in self.extra_nodes(call.args_start, call.args_end) {
                    self.dump_node(arg, source, indent + 1, out);
                }
            }
            NodeTag::GenericCallExpr => {
                let call = self.generic_call_expr(node);
                writeln!(out, "{pad}GenericCallExpr").unwrap();
                self.dump_node(call.callee, source, indent + 1, out);
                writeln!(out, "{pad}  TypeArgs").unwrap();
                for targ in self.extra_nodes(call.targs_start, call.targs_end) {
                    self.dump_node(targ, source, indent + 2, out);
                }
                for arg in self.extra_nodes(call.args_start, call.args_end) {
                    self.dump_node(arg, source, indent + 1, out);
                }
            }
            NodeTag::UnaryExpr => {
                writeln!(
                    out,
                    "{pad}UnaryExpr {}",
                    self.token_text(self.node_main_token(node), source)
                )
                .unwrap();
                self.dump_node(NodeIndex(data.lhs), source, indent + 1, out);
            }
            NodeTag::BinaryExpr => {
                writeln!(
                    out,
                    "{pad}BinaryExpr {}",
                    self.token_text(self.node_main_token(node), source)
                )
                .unwrap();
                self.dump_node(NodeIndex(data.lhs), source, indent + 1, out);
                self.dump_node(NodeIndex(data.rhs), source, indent + 1, out);
            }
            NodeTag::TernaryExpr => {
                let t = self.ternary_expr(node);
                writeln!(out, "{pad}TernaryExpr").unwrap();
                self.dump_node(t.cond, source, indent + 1, out);
                self.dump_node(t.then_branch, source, indent + 1, out);
                self.dump_node(t.else_branch, source, indent + 1, out);
            }
            NodeTag::CastExpr => {
                writeln!(out, "{pad}CastExpr").unwrap();
                self.dump_node(NodeIndex(data.lhs), source, indent + 1, out);
                self.dump_node(NodeIndex(data.rhs), source, indent + 1, out);
            }
            NodeTag::DefaultExpr => {
                writeln!(out, "{pad}DefaultExpr").unwrap();
                self.dump_node(NodeIndex(data.lhs), source, indent + 1, out);
            }
            NodeTag::AssertExpr => {
                let a = self.assert_expr(node);
                writeln!(out, "{pad}AssertExpr").unwrap();
                self.dump_node(a.cond, source, indent + 1, out);
                self.dump_node(a.msg, source, indent + 1, out);
            }
            NodeTag::DiscloseExpr => {
                writeln!(out, "{pad}DiscloseExpr").unwrap();
                self.dump_node(NodeIndex(data.lhs), source, indent + 1, out);
            }
            NodeTag::EmitExpr => {
                writeln!(out, "{pad}EmitExpr").unwrap();
                self.dump_node(NodeIndex(data.lhs), source, indent + 1, out);
            }
            NodeTag::StructLitExpr => {
                let lit = self.struct_lit_expr(node);
                writeln!(out, "{pad}StructLitExpr").unwrap();
                self.dump_node(lit.type_node, source, indent + 1, out);
                for field in self.extra_nodes(lit.fields_start, lit.fields_end) {
                    self.dump_node(field, source, indent + 1, out);
                }
            }
            NodeTag::StructLitField => {
                let field = self.struct_lit_field(node);
                writeln!(
                    out,
                    "{pad}StructLitField {}",
                    self.token_text(field.name_token, source)
                )
                .unwrap();
                self.dump_node(field.value, source, indent + 1, out);
            }
            NodeTag::SpreadExpr => {
                writeln!(out, "{pad}SpreadExpr").unwrap();
                self.dump_node(NodeIndex(data.lhs), source, indent + 1, out);
            }
            NodeTag::BytesLitExpr => {
                let lit = self.bytes_lit_expr(node);
                writeln!(out, "{pad}BytesLitExpr").unwrap();
                for elem in self.extra_nodes(lit.elems_start, lit.elems_end) {
                    self.dump_node(elem, source, indent + 1, out);
                }
            }
            NodeTag::ArrowExpr => {
                let arrow = self.arrow_expr(node);
                writeln!(out, "{pad}ArrowExpr").unwrap();
                for p in self.extra_nodes(arrow.params_start, arrow.params_end) {
                    self.dump_node(p, source, indent + 1, out);
                }
                if let Some(ret) = arrow.ret_type {
                    writeln!(out, "{pad}  ReturnType").unwrap();
                    self.dump_node(ret, source, indent + 2, out);
                }
                self.dump_node(arrow.body, source, indent + 1, out);
            }
        }
    }
}

/// Parse a Compact natural number literal (`decimal`, `0x` hex, `0b` binary, `0o` octal) into `u128`.
pub fn parse_nat_u128(raw: &str) -> Option<u128> {
    if let Some(hex) = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X")) {
        let trimmed = hex.trim_start_matches('0');
        if trimmed.is_empty() {
            return Some(0);
        }
        u128::from_str_radix(trimmed, 16).ok()
    } else if let Some(bin) = raw.strip_prefix("0b").or_else(|| raw.strip_prefix("0B")) {
        let trimmed = bin.trim_start_matches('0');
        if trimmed.is_empty() {
            return Some(0);
        }
        u128::from_str_radix(trimmed, 2).ok()
    } else if let Some(oct) = raw.strip_prefix("0o").or_else(|| raw.strip_prefix("0O")) {
        let trimmed = oct.trim_start_matches('0');
        if trimmed.is_empty() {
            return Some(0);
        }
        u128::from_str_radix(trimmed, 8).ok()
    } else {
        let trimmed = raw.trim_start_matches('0');
        if trimmed.is_empty() {
            return Some(0);
        }
        trimmed.parse::<u128>().ok()
    }
}

/// Parse a Compact natural number literal into `u64`.
pub fn parse_nat_u64(raw: &str) -> Option<u64> {
    parse_nat_u128(raw).and_then(|v| u64::try_from(v).ok())
}

/// Parse a Compact natural number literal into `u32`.
pub fn parse_nat_u32(raw: &str) -> Option<u32> {
    parse_nat_u128(raw).and_then(|v| u32::try_from(v).ok())
}

/// Compute the minimum bit width needed to represent a non-negative integer literal
/// (supporting arbitrary-length decimal/hex/binary/octal literals up to 248+ bits for `Uint<0..max>`).
/// Returns `None` if `raw` is malformed; returns `Some((is_zero, bit_width))` where `bit_width` is
/// the number of bits needed to hold the inclusive upper bound `max` (e.g. `0` -> 0 bits, `1` -> 1 bit, `255` -> 8 bits).
pub fn nat_literal_bit_width(raw: &str) -> Option<(bool, u32)> {
    if let Some(v) = parse_nat_u128(raw) {
        return Some((v == 0, 128 - v.leading_zeros()));
    }
    // Arbitrary-precision fallback for > 128-bit range bounds (e.g. `Uint<0..999999999999...>`).
    let (radix, digits) = if let Some(h) = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X"))
    {
        (16u32, h)
    } else if let Some(b) = raw.strip_prefix("0b").or_else(|| raw.strip_prefix("0B")) {
        (2u32, b)
    } else if let Some(o) = raw.strip_prefix("0o").or_else(|| raw.strip_prefix("0O")) {
        (8u32, o)
    } else {
        (10u32, raw)
    };
    // Big-endian base-2^32 limbs (little-endian stored in `limbs`).
    let mut limbs: Vec<u32> = Vec::new();
    for ch in digits.chars() {
        let d = ch.to_digit(radix)?;
        let mut carry = d as u64;
        for limb in &mut limbs {
            let prod = (*limb as u64) * (radix as u64) + carry;
            *limb = prod as u32;
            carry = prod >> 32;
        }
        if carry > 0 {
            limbs.push(carry as u32);
        }
    }
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    if limbs.is_empty() {
        return Some((true, 0));
    }
    let top = *limbs.last().unwrap();
    let bits = ((limbs.len() as u32 - 1) * 32) + (32 - top.leading_zeros());
    Some((false, bits))
}

/// Compute `(is_zero, bit_width(n - 1))` for an exclusive `Uint<0..n>` upper bound literal.
///
/// For `n == 0`, returns `Some((true, 0))` (invalid empty range).
/// For `n == 1`, `n - 1 == 0`, returns `Some((false, 0))`.
/// For `n == 256`, `n - 1 == 255`, returns `Some((false, 8))`.
pub fn nat_literal_exclusive_bit_width(raw: &str) -> Option<(bool, u32)> {
    if let Some(v) = parse_nat_u128(raw) {
        if v == 0 {
            return Some((true, 0));
        }
        let max_val = v - 1;
        return Some((false, 128 - max_val.leading_zeros()));
    }
    let (radix, digits) = if let Some(h) = raw.strip_prefix("0x").or_else(|| raw.strip_prefix("0X"))
    {
        (16u32, h)
    } else if let Some(b) = raw.strip_prefix("0b").or_else(|| raw.strip_prefix("0B")) {
        (2u32, b)
    } else if let Some(o) = raw.strip_prefix("0o").or_else(|| raw.strip_prefix("0O")) {
        (8u32, o)
    } else {
        (10u32, raw)
    };
    let mut limbs: Vec<u32> = Vec::new();
    for ch in digits.chars() {
        let d = ch.to_digit(radix)?;
        let mut carry = d as u64;
        for limb in &mut limbs {
            let prod = (*limb as u64) * (radix as u64) + carry;
            *limb = prod as u32;
            carry = prod >> 32;
        }
        if carry > 0 {
            limbs.push(carry as u32);
        }
    }
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    if limbs.is_empty() {
        return Some((true, 0));
    }
    // Subtract 1 from the little-endian base-2^32 representation.
    for limb in &mut limbs {
        if *limb > 0 {
            *limb -= 1;
            break;
        }
        *limb = u32::MAX;
    }
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    if limbs.is_empty() {
        return Some((false, 0));
    }
    let top = *limbs.last().unwrap();
    let bits = ((limbs.len() as u32 - 1) * 32) + (32 - top.leading_zeros());
    Some((false, bits))
}

/// Unquote and unescape a Compact string literal (`"..."` or `'...'`) into its exact UTF-8 byte sequence.
pub fn unescape_string_bytes(raw: &str) -> Vec<u8> {
    let inner = if (raw.starts_with('"') && raw.ends_with('"') && raw.len() >= 2)
        || (raw.starts_with('\'') && raw.ends_with('\'') && raw.len() >= 2)
    {
        &raw[1..raw.len() - 1]
    } else {
        raw
    };
    let mut out = Vec::with_capacity(inner.len());
    let mut chars = inner.chars().peekable();
    while let Some(c) = chars.next() {
        if c != '\\' {
            let mut buf = [0u8; 4];
            out.extend_from_slice(c.encode_utf8(&mut buf).as_bytes());
            continue;
        }
        match chars.next() {
            Some('n') => out.push(b'\n'),
            Some('r') => out.push(b'\r'),
            Some('t') => out.push(b'\t'),
            Some('0') => out.push(0),
            Some('b') => out.push(0x08),
            Some('f') => out.push(0x0C),
            Some('v') => out.push(0x0B),
            Some('\\') => out.push(b'\\'),
            Some('"') => out.push(b'"'),
            Some('\'') => out.push(b'\''),
            // Backslash line continuation
            Some('\n') => {}
            Some('\r') => {
                if chars.peek() == Some(&'\n') {
                    chars.next();
                }
            }
            Some('x') => {
                let mut hex = String::new();
                for _ in 0..2 {
                    if let Some(&h) = chars.peek()
                        && h.is_ascii_hexdigit()
                    {
                        hex.push(h);
                        chars.next();
                    }
                }
                if let Ok(byte) = u8::from_str_radix(&hex, 16) {
                    out.push(byte);
                }
            }
            Some('u') => {
                if chars.peek() == Some(&'{') {
                    chars.next();
                    let mut hex = String::new();
                    while let Some(&h) = chars.peek() {
                        chars.next();
                        if h == '}' {
                            break;
                        }
                        hex.push(h);
                    }
                    if let Ok(cp) = u32::from_str_radix(&hex, 16)
                        && let Some(ch) = char::from_u32(cp)
                    {
                        let mut buf = [0u8; 4];
                        out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                    }
                } else {
                    let mut hex = String::new();
                    for _ in 0..4 {
                        if let Some(&h) = chars.peek()
                            && h.is_ascii_hexdigit()
                        {
                            hex.push(h);
                            chars.next();
                        }
                    }
                    if let Ok(cp) = u32::from_str_radix(&hex, 16)
                        && let Some(ch) = char::from_u32(cp)
                    {
                        let mut buf = [0u8; 4];
                        out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                    }
                }
            }
            Some(other) => {
                let mut buf = [0u8; 4];
                out.extend_from_slice(other.encode_utf8(&mut buf).as_bytes());
            }
            None => {}
        }
    }
    out
}
