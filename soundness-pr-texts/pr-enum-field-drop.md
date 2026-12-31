# Drop what a Rust struct's enum field holds

A Rust struct with an enum field was dropped as if the field owned nothing. A box or vector moved into it stayed promised to its owner after Rust had freed it:

    pub enum E { A(u32), B(Box<u32>) }
    pub struct W { pub e: E }
    pub fn f(v: Box<u32>) { let w = W { e: E::B(v) }; }

`fn f(v: Box<u32>) { owns Box<u32>(v); }` verified, and the true contract, `consumes Box<u32>(v)`, was refused. The same was open for an `Option<T>` field of a generic struct.

Such a struct now gets the cleanup that a direct field has: drop glue with a stated contract if a variant holds a box, the abstract drop `mem::drop<W>` if it holds a vector or a value of a type parameter. What each crate type holds is indexed once per import, following each owning edge once.

Some correct proofs that passed because the drop was ignored now need one more line before it: `fold(E(E::B(v)))`, one per nested level. No proof in the repository changes.

## Design check
- Part: Rust import (front end), no kernel or search change
- Why this part: the drop was lost when the source was lowered
- Fast: lookup by type id in an index built once per import; scaling test `transitive_payload_owners_visit_each_owning_edge_once` at 16, 64 and 256 types
- Slow: unchanged
- Fact-stable: no facts read during lowering
- Failure: names the missing glue contract, or the enum resource to fold

## Tests
`charon_a_struct_drops_what_its_enum_field_holds`, the scaling test, `scripts/check.sh`. The full nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
