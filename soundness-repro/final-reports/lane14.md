# Lane 14 final report (18:25 UTC): resource algebra

Fixed and merged: 39 (#7590), 64 and 97 (#7611), 145 and 165 (#7631), 65 and 96 (#7676), 62 choice 1 (#7694,
its `Box<T>` regression repaired by #7749), #7652.
Open: 228 (severe, with two instances of equal arguments sharing one hidden pointer), 83 (lane 16), 62 choice 2.
#7710 is NOT mergeable. Tried: a hidden pointer's name lasts one `fold` or `unfold`
(claude/soundness-14-witness-per-opening 24eddcda2e, not for merge): refuses the false programs run, but also 7
hand-written true ones, and a second unfold/fold in one function unless the proof names the pointer. A real fix
probably gives each folded instance its own identity, which changes how equal instances are counted: design decision.
Defects accepting nothing false: `click expand` turns a `close()` on `a + n[0] - n[0] == address(c)` into a
`rewrite` that does not verify; panic at eval/memory_loads.rs:6350 on `owns *s; fact s->m[*q][1] == 0`; internal
error "fold body requirement has no source spelling" for a resource whose pointer is a local's address.
Suspicion: locks, joins and published payloads may record no memory step.
