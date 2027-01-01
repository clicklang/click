# Give a resource's `let` pointer a new name when the resource may have been replaced

A pointer that a resource body binds with `let` was named by the definition, its position, its arguments and the word it is packed in. That name stayed the same across a call that takes the resource and hands it back, although the callee may close it around another pointer. A proof could then use what it knew of the old pointer for the new one. With `resource bx(b) { let q: int32* where b->p == q; owns b->p; owns q[0..1]; }` and a callee that ensures `b->p != old(b->p)`, a caller proved `0 == 1`.

The name now also carries the stretch of the path it belongs to. A new stretch starts at everything that could hand back a resource closed by someone else: a call or a loop that owns a resource with a body, a lock, a thread's join, a published payload, and branches of which one folded it. A step that is not listed as harmless starts a new stretch as well, so an oversight can lose a proof but not accept a false one. A fold records the pointer it closed the body with, so opening it again on the same stretch gives that pointer back.

A second defect in the same place: a word's recorded origin was taken for the witness without checking the body's own equation. A proof that knew `w == address(q)` used `q` for `w == address(cell) + n[0]` and proved 5 where the function returns 7. The origin is now used only if the equation holds of it, tag included.

A third one, next to it: `separate(some(0), ...)` and `contains(some(0), ...)` name a resource by its arguments, which don't say what it covers when its body, or a resource inside it, hides a pointer. Such a fact stayed after the resource was opened and closed around another pointer, and `unfold` recorded one by itself; two of them together proved `0 == 1`. A resource proposition can no longer name such a resource, and no step records one: "a resource proposition cannot name `some`, which hides a pointer: its arguments do not say what it covers".

When `pthread_create` fails, the resources held at the call come back. Their hidden pointers now come back with them, so a fold made before the result was tested no longer counts.

What changes for proofs:
- What the body says of the pointer is known again after `unfold`. A proof that needs it between two calls may need `unfold(c(x)); fold(c(x));` there.
- An equation between the hidden pointer and another one no longer survives a call that could have changed it. An equation with owned memory, such as `b->p == q`, still carries it.
- `fold` now takes the pointer that the body equates the witness with (`b->p == q`), so `b->p = z; fold(bx(b));` passes. The fold still has to prove the body of that pointer. Its message for a pointer it can't determine lists this form.

- A proof can no longer state or learn that a resource contains its hidden child, or is separate from other memory, while it is folded. Unfold it and name what it held. Two existing proofs did so and pass with those steps deleted.
- A call or a loop that takes one resource renews the hidden pointers of the others too.

None of 1,769 everyday test programs is lost, and one of 375 files in design/ and examples/ needed those four lines deleted. Of 3,499 harder programs, 4 correct ones are lost, and two of those pass with the extra line above.

## Design check
- Part: resource checking (fast)
- Why this part: every fold and opening of a body with a `let` pointer needs its name
- Fast: per `let` pointer, map lookups keyed by a hash of definition, arguments, position, opening count, stretch and word, and one equality query when a fold compares the last opening's pointer with the body's. A call passes once over its own clauses and its own resources' facts. A new stretch is O(1)
- Scaling: `calls_that_renew_witnesses_are_linear_in_the_calls`, `a_call_that_renews_witnesses_is_linear_in_the_live_views`, `reopening_a_witness_resource_across_calls_is_linear_in_the_calls`, `opening_a_witness_resource_does_not_walk_the_path_since_it_closed`, `equal_instances_that_hide_pointers_are_linear_in_the_instances`
- The mark 'hides a pointer' is computed once when definitions are installed, following each containment edge once
- Slow: not used
- Fact-stable: 0 failures of 562,684
- Failure: the fold names the `let` pointer it can't determine; otherwise the unproved equality is named

## Tests
12,003 unit and scaling tests, all mdtests outside the nightly set, Clippy, the fact-stability audit. New mdtests cover calls, loops, branches, locks, joins and tags, with their true controls. Two tests that expected a refusal of a correct program now expect it to pass, and three that checked the containment fact check other facts of the same body. The full nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
