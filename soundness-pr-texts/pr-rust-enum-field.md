# Read a crate enum in a datatype field as its logical value

In a crate unit, a contract about a crate enum whose payload is another crate enum failed with "internal error: elaboration could not type this constructor". The parser read the payload's path as the enum's program type, which a binder needs, but a datatype field holds its logical value, as the imported schema has it. #8173 fixed the same mistake for type arguments; this fixes it for fields. Records are unchanged.

The new fixture `crate-enum-payloads` covers Option, Result, nested, Vec and generic-enum payloads, plus a generic function used at a crate enum. A gate test refuses ten false variants. A nightly test covers search-free replay, `click expand` and the raise-lower audit. `rust.md` now also gives the qualified type-argument form, and says that `==` on an `Option<Box<u32>>` compares the variant and the box's address; for the contents, write `*b` in the `Some(b)` arm.

Design check
- Part: surface parsing of datatype fields (fast); no new reasoning
- Why this part: the field's type was read wrongly where it is written; the checker was right to refuse the mismatch
- Fast: one conversion of the type just parsed, with no lookup or scan; no scaling test, as the work doesn't depend on facts, states or program size
- Slow: not touched
- Fact-stable: reads no facts; the term depends only on the written type. `scripts/audit.sh fact-stability`: 0 failing, records unchanged
- Failure: unchanged; a false claim is an unclosed goal

Tests, on master f77ae569a6: the gate, Clippy, and the 119 Rust enum, option, result, variant, generic, drop and vector tests with live Charon, ignored ones included. Not run: the nightly suite, and the expansion and raise-lower audits over the whole corpus.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
