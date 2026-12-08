# Shadowed slice in a Rust loop invariant (checkpoint, unfixed)

`repro.click` reproduces a verifier defect. It is not yet a regression test.
After `let (bytes, _rest) = bytes.split_at(...)`, a `have` at
`loop(0).entry` reads `bytes` as the local, but the loop's invariant
`bytes.len() % 4u64 == 0u64` reads the parameter. Verification stops at
"loop 0 invariant 1 entry … goal: old(bytes.len()) % 4u64 == 0u64".

Cause, from reading the code:
- `elaborate_loop_invariants` passes no source layout for a prelowered
  (Rust) function, so an invariant keeps `bytes` as `BindingName::Named`.
- `MemoryState::resolve_binding` returns a `Named` object binding without
  declared storage, here the parameter, before it consults the visible
  local scopes.
- A C invariant gets the loop head's source bindings from its layout. A
  `have` resolves through the current state's visible local.

The fix is to give Rust invariants the loop head's visible locals. When it
lands, turn `repro.click` into a regression test that expects verification
to pass, and remove this README.
