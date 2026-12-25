Title: Expand a struct member's address argument as the member

Design check
- Part: tactic expansion (slow)
- Why this part: only the text `click expand` writes for a call argument changes; no reasoning is added
- Fast: not touched
- Slow: no search and no new budget; the member is found from the object's recorded layout and the address's byte offset. Expansion writes `&gs.b`, which authors can already write
- Fact-stable: lowering is unchanged and no facts are read
- Failure: an address that is not a member of a known struct object is written as before

`click expand` wrote the C argument `&gs.b` as `&load<int32>(byte_offset(gs, 4))`. That form drops the member's bounds, so it reads back as a different pointer and the expanded proof fails. Expansion now writes the member, for global, file-static, function-static and local structs, including nested members.

Separately, `&load<T>(p)` was read as the address of a C function when the program defines a function named `load`. It is now read as a typed load's address.

Not covered: elements of an array member (`&gs.r[1]`) and members of a struct-array element (`&ga[1].b`), which still fail to expand.

Tests: `a_struct_member_address_argument_expands_as_the_member` and `a_typed_load_address_parses_beside_a_function_named_load`. The nightly expansion tests were run; the rest of nightly was not.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
