# Lane 17 final report (19:28 UTC): allocation

Merged: #7576, 31, 32 (#7593), 47 (#7620), 73, 94, 106, 148, half of 95 (#7638), 197 (#7667), 207 (#7687).
For the user: #7705 (speed, 275 code lines, draft, CI green); 72 on claude/soundness-17-resource-moments 5e56d9b8.
72: true claims lost are cha3, cha6 (changed then restored) and che8 (at loop entry). Smallest false program (cka5):
`requires *n == 1; requires separate(vec(n,d), memory(*slot))`, same `ensures`, body `*n = 2`; still accepted by 037cbc69.
1,766 attack programs; nightly, whole-tree audits and Rust import tests not run.
Still open on that branch: 8, 95 with 46, 86, 83.
Suspicions: Rust `Box` released by C `free` (unanswered). Crash, nothing false: with #7705, a constant capacity of 1,000,000 in an
iterated clause panics "load interner capacity exhausted". Internal errors: an oversized range stated by the caller.
Not reached: `aligned_alloc`, flexible array members, array `new`.

Correction (19:32): cha3 writes only a local and cha6 only an unrelated cell, so ANY write drops the fact; cka4 is the changed-then-
restored case; che8 was bad evidence, che9 shows the loop-entry loss. 43 programs: claude/soundness-17-allocation 39ca59f2, attacks/lane-17/.
