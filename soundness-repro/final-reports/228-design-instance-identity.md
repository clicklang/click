# "Name each instance": a design for #228 (lane 14, sketch, nothing implemented)

Problem: `resource r(k: int32) { let q: int32* where 0 == 0; owns cell(q); }` hides a pointer, and Click names it from
the resource and its arguments, so two separate `r(0)` share it and it survives the resource being replaced.

Design: every owned resource whose body hides a pointer carries an identity, and the pointer is named by identity.
- `fold` creates an identity and records its pointer; `unfold` reads the pointer of the instance it opens.
- An instance from outside (entry, call result, lock, join, loop head, branches that differ) gets a new identity with
  an unknown pointer. An instance folded inside another keeps its identity. `unfold` never guesses from an address.
- A call that takes `r(0)` and returns one returns a different instance, which closes #228. Every supplier must create one.

Users: nothing changes with one instance per argument list; with several, the proof names which to open (`owns s: r(0)`
exists, but two named `r(0)` hit an internal error, "unbound variable `q`"). To keep a pointer across a call that takes
the resource, the contract must say so, for example by making it an argument.

Counting: today two loose `r(0)` merge, and opening one uses up both. Proposed: resources that hide a pointer never merge.
Open: `owns 3 of r(0)` for them; simplest is to refuse a quantity other than 1 (no use found in the repo).

Expected to keep all 7 true programs that the per-opening rule lost. Size guess: 500 to 1,000 non-test lines.
Risks: whether `ResourceOccurrenceId` survives folding into a parent (unchecked), and expansion writing the choice back.

Question for the user: may Click treat resources that hide a pointer as separate, never-merged instances, with the proof
naming which one it opens when there are several?
