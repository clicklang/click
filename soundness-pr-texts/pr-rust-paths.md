An imported contract is refused when its function is defined differently here (#7752). That comparison also refused identical Rust functions whose crates sit at different paths, because a function's locals and string literals name their source's path. Values the compiler adds count as locals, so even `fn peek<T: Copy>(value: &T) -> T { *value }` was refused.

The imported crate is now read under this crate's source path for the comparison, as C sources already are. Only the comparison changes: local identities stay as they are, and so does proof syntax that names a path, such as `"borrow.rs"::head.local(0)`.

## Effect

I copied 78 crates from `design/charon-trial` to another path and imported each original's sidecar beside its copy. 72 are accepted. The other six are refused at equal paths too, for conflicting resource declarations or a type the import does not bring in. Before this change, most were refused.

A copy whose function, or a function it calls, really differs is still refused. As a check, I changed one operator in one copy, 193 times across the crates. The verdict was always the one given when the paths are equal: 130 are refused. For the 63 accepted, the original proof verifies on the changed copy as well.

## Cost

At most one more lowering for each imported Rust crate at a different path, and none otherwise. On the six largest of those crates, `verify` takes 0.11 to 0.14 s with equal or different paths.

`RESOURCE_SEMANTICS_VERSION` is unchanged: no proof's meaning changes, and nothing accepted before is refused.

## What ran

- The workspace gate: 11,052 of 11,063 pass. The other 11 need the Rust frontend, which is not installed here. The new cases in `an_import_is_compared_between_two_rust_programs` run in the gate and pass.
- `verify --locked examples`: all 159 sidecars verify.
- 17 targeted nightly C++ and Bitcoin tests pass. Clippy, with `needless_borrows_for_generic_args` allowed, is clean.

Not run: Rust captures made fresh by the Rust frontend, json-c, cJSON and the rest of the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
