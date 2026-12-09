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

pub mod lexer;
pub mod parser;

pub use parser::{ParseResult, parse};

#[cfg(test)]
mod tests {
    use compact_span::SourceMap;
    use compact_test_utils::assert_compact_snapshot;

    use super::parse;

    fn parse_and_dump(src: &str) -> String {
        let mut sm = SourceMap::new();
        let file = sm.add_file("test.compact", src);
        let result = parse(sm.get(file));
        assert!(
            !result.diagnostics.has_errors(),
            "unexpected parse errors: {:?}",
            result.diagnostics
        );
        result.ast.dump(src)
    }

    #[test]
    fn parse_counter_contract() {
        assert_compact_snapshot!(
            r#"
            // Counter example
            import CompactStandardLibrary;

            export ledger round: Counter;

            export circuit increment(): [] {
              round.increment(1);
            }
            "#,
            parse_and_dump
        );
    }

    #[test]
    fn parse_pure_add_circuit() {
        assert_compact_snapshot!(
            r#"
            export circuit add(a: Field, b: Field): Field {
              return a + b;
            }
            "#,
            parse_and_dump
        );
    }

    #[test]
    fn rejects_leading_zero_decimal_literals() {
        for bad in [
            "export circuit f(): Field { return 01; }",
            "export circuit f(): Field { return 00; }",
            "export circuit f(): Field { return 0123; }",
        ] {
            let mut sm = SourceMap::new();
            let id = sm.add_file("test.compact", bad);
            let parsed = parse(sm.get(id));
            assert!(
                parsed
                    .diagnostics
                    .diagnostics
                    .iter()
                    .any(|d| d.message.contains("leading 0")),
                "expected leading-zero error for `{bad}`, got: {:?}",
                parsed.diagnostics
            );
        }

        let valid = r#"
            pragma language_version >= 0.16.0;
            export circuit f(): Field {
              const a = 0;
              const b = 0x01;
              const c = 0b01;
              const d = 0o07;
              for (const i of 0..3) {
                assert(i >= 0, "ok");
              }
              return (a + b + c + d) as Field;
            }
        "#;
        let mut sm = SourceMap::new();
        let id = sm.add_file("valid.compact", valid);
        let parsed = parse(sm.get(id));
        assert!(
            !parsed.diagnostics.has_errors(),
            "valid literals failed: {:?}",
            parsed.diagnostics
        );
    }

    #[test]
    fn parses_generic_circuit_ref_in_map_and_fold() {
        let src = r#"
            circuit id<T>(x: T): T { return x; }
            circuit combine<T>(acc: T, x: T): T { return x; }
            export circuit f(v: Vector<2, Field>): [Vector<2, Field>, Field] {
              const m = map(id<Field>, v);
              const r = fold(combine<Field>, 0 as Field, v);
              return [m, r];
            }
        "#;
        let mut sm = SourceMap::new();
        let id = sm.add_file("test.compact", src);
        let parsed = parse(sm.get(id));
        assert!(
            !parsed.diagnostics.has_errors(),
            "failed to parse generic ref in map/fold: {:?}",
            parsed.diagnostics
        );
    }
}
