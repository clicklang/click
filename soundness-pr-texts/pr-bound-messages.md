**Problem.** Mistakes with type bounds were reported as internal errors. None of this accepted a false claim.

```click
bound Tag<T> {}
instance Tag<int> {}
instance Tag<int32> {}
```

printed `internal error: Click did not classify this verifier failure` above the real message. And in

```click
bound Tag<T> {}
predicate same<T: Tag>(x: T) { x == x }
theorem t(x: int32) {
    ensures 0 == 0 by { have same(x) by { reveal(same(x)); close(); } close(); }
}
```

the refusal was `internal error: elaboration could not type this predicate call`, which never names the bound. The second problem is older than #7895: it also happens with `T: uintn`.

**Fix**
- Conflicting instances, duplicate bounds and the other malformed bound and instance declarations found in `bounds.rs` are type errors.
- A `have` or `reveal` of a predicate whose bound is not met names it: ``type `int32` has no instance of `Tag` ``, or ``type parameter `U` requires the bound `U: Tag` ``.
- A `have` that calls a function whose bound is not met, such as `have count(x) == count(x)`, had the same defect ("could not type this C value") and now gives the same message.

Only the wording and the error kind change; what Click accepts does not.

**Not covered.** A bounded function called inside a lambda that is passed to a theorem is still refused with a message about converting a C value, not about the bound.

**Tests**
- New: `malformed_bound_declarations_are_type_errors` and `a_proof_step_names_the_bound_its_call_does_not_meet`, the second with true controls. Both fail on master 25521bab.
- `scripts/check.sh` (11,020 + 5 tests, Rust-import tests included) and `scripts/check.sh --docs-only` pass on this head, which contains master 25521bab.
- `cargo clippy --all-targets -- -D warnings` stops on one error that is already in master and not touched here (`needless_borrows_for_generic_args` in `tests/rust_import/generic_traits.rs:399`). On the same change over master 80966e35 it passes.
- Not run: the nightly suite.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
