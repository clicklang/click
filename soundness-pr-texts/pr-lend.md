# Lend a held resource beside an unrelated owner

Design check
- Part: planning a call's borrows (fast)
- Why this part: every call that views a held resource has to establish that the resource's body is apart from what the caller keeps.
- Fast: one lookup in the caller's held partition, by the occurrence of the lent resource, for each lent composite. Building that partition costs one removal per open `with` scope. Scaling test `a_held_head_is_lent_beside_symbolic_owners_without_a_boundary_check` grows the number of unrelated owners.
- Slow: not touched
- Fact-stable: no lowered term changes. The fact-stability audit has the same failure and refused counts with and without the change.
- Failure: unchanged. Where the lookup does not apply, the call still asks for the separation it asked for before.

A call that only views a resource the caller holds was refused when the caller also owned something unrelated at a symbolic address. Click compared the resource's body with every other owner by address, and could not tell them apart. But a resource the caller holds is already separate from the caller's other owners, so its body is too. Click now reads that from the partition.

The address comparison stays in two cases:
- the resource's body is open in a `with`, so the resource is listed beside its own body;
- the resource's definition reads a cell it does not own, so its cells may have moved since it was folded.

Results from randomly generated programs, comparing this change with its base:
- Correct programs: of 1,850 that were refused, at least 1,554 now verify. 5,959 of 6,245 verify in all.
- False programs: none of 2,015 is accepted, and none of 1,409 more aimed at this lookup.
- 178 hand-written false programs, about 150 of them usable: none is accepted that master refuses.

Still refused:
- 286 of the 6,245 correct programs. In 248 of them an ordinary store runs while a resource is folded, and Click forgets a value the resource depends on. The smallest example has no call in it and master refuses it too.
- A resource that lists a pointer's own clause after the cells it points to, or that reaches the cells through a hidden `let`.

Little or no testing: a `with` around a whole loop, and recursive, conditional and iterated resources.

Tests: two calls that now verify, one open resource that is still refused, the edited test described above, and the scaling test.

Validation, on top of the change it builds on: the full gate, 11,341 of 11,341 passed; formatting and Clippy are clean. The random and hand-written programs, the audits and the benchmark ran on an earlier merge with the same verifier change. The raise-lower audit has the same failures with and without it. `scripts/benchmark-verify.py` on its three default examples shows no slowdown. The nightly suite was not run.

🤖 Generated with [Claude Code](https://claude.com/claude-code)

https://claude.ai/code/session_011RV43HNHuPH2Uscyn7LTH8
