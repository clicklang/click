# Results on the row 313/346/348 series

Master `1682ba26c5`, and the series with `contains-chain-on-top.patch` on it
(tree `de1196f347`, patches from `claude/soundness-17-allocation` at
`3fa1d6d787`). Release builds of the CLI, one program per run.

| Set | True | Refused before | Refused after | Won back | Newly lost |
|---|---|---|---|---|---|
| gen, gen2, gen3, hand-written | 1,714 | 105 | 2 | 105 | 2 |
| gen4 | 845 | 206 | 16 | 190 | 0 |
| gen5 | 369 | 65 | 20 | 45 | 0 |
| gen9 `9 450` | 2,250 | 635 | 578 | 81 | 24 |
| gen9 `77 600` | 3,000 | 847 | 789 | 85 | 27 |

| Set | False | Fails without the claim too | Master accepts | Series accepts |
|---|---|---|---|---|
| gen4 | 29 | 0 | 17 | 0 |
| gen5 | 25 | 0 | 19 | 0 |
| gen9 `9 450` | 1,681 | 165 | 52 | 0 |
| gen9 `77 600` | 2,227 | 229 | 80 | 0 |

Ten more programs of the first set (`callret freshz`) are left out: a callee that
owns the resource may change what it covers, so refusing them is right.
Without the `contains` patch, measured on the previous version (tree
`c605610e0c`, master `0395733bd6`), 125 programs of the first three sets are
newly lost, 123 of them `contains` claims.

Struct copies (`../struct-copies`, 1,400 programs): 0 false accepted and the
same totals on both builds.

## The 53 newly lost

**Two from gen2**: `box_mix__with_q__freshz`, `box_mix__with_p__freshz`. The claim
`separate(boxm(n), memory(*z))` stays refused. `separate(at(function.entry,
boxm(n)), memory(*z))`, a claim about the earlier state, verifies.

**51 from gen9.** 48 verify, claim unchanged, with one added line; the repaired
programs are in `repaired-random/`. Three have no one-line repair among those
tried (the claim itself, its present form, and the present pair, at every
earlier line; the entry pair just before the claim). All three trade buffers
between two open resources. In `nest283` the claim verifies and a later
`n->data == d1` is what fails.

| Program | Lost claim | Added line | Placed after |
|---|---|---|---|
| g9 field010__T0pair | `separate(l1, at(function.entry, l2))` | `separate(l1, l2)` | `}` |
| g9 field019__T1buf | `separate(l1, memory(d2[0..4]))` | `separate(l1, memory(d2[0..4]))` | `have m->data == d2` |
| g9 field034__T0buf | `separate(at(function.entry, l1), memory(d2[0..4]))` | `separate(at(function.entry, l1), memory(d2[0..4]))` | `unfold(l2);` |
| g9 field038__T0pair | `separate(at(p2, l2), l1)` | `separate(at(p2, l2), l1)` | `let p2 = statement(4).entry;` |
| g9 field074__T1pair | `separate(l1, at(p1, l2))` | `separate(l1, l2)` | `}` |
| g9 field118__T3buf | `separate(l1, memory(d2[0..4]))` | `separate(l1, memory(d2[0..4]))` | `have m->data == d2` |
| g9 field121__T2buf | `separate(l1, memory(w[0..4]))` | none found | |
| g9 field229__T2pair | `separate(l2, at(function.entry, l1))` | `separate(at(function.entry, l1), at(function.entry, l2))` | `}` |
| g9 field244__T3pair | `separate(l2, at(p1, l1))` | `separate(l1, l2)` | `}` |
| g9 field300__T0buf | `separate(l2, memory(d1[0..4]))` | `separate(l2, memory(d1[0..4]))` | `have n->data == d1` |
| g9 field404__T2buf | `separate(l2, memory(d1[0..4]))` | `separate(l2, memory(d1[0..4]))` | `have n->data == d1` |
| g9 field422__T3buf | `separate(l2, memory(d1[0..4]))` | `separate(l2, memory(d1[0..4]))` | `have n->data == d1` |
| g9 nest046__T2pair | `separate(at(function.entry, R(n)), R(m))` | `separate(at(function.entry, R(n)), at(function.entry, R(m)))` | `}` |
| g9 nest137__T0pair | `separate(R(n), at(function.entry, R(m)))` | `separate(R(n), R(m))` | `}` |
| g9 nest141__T3pair | `separate(R(n), at(function.entry, R(m)))` | `separate(R(n), R(m))` | `}` |
| g9 nest172__T3pair | `separate(at(p3, R(m)), at(function.entry, R(n)))` | `separate(R(n), R(m))` | `}` |
| g9 nest199__T0pair | `separate(R(m), at(function.entry, R(n)))` | `separate(R(n), R(m))` | `}` |
| g9 nest283__T1pair | `separate(R(n), R(m))` | `separate(at(function.entry, R(n)), at(function.entry, R(m)))` | `}` |
| g9 nest292__T2pair | `separate(R(n), at(function.entry, R(m)))` | `separate(R(n), R(m))` | `let p1 = statement(2).entry;` |
| g9 nest426__T3pair | `separate(R(n), at(function.entry, R(m)))` | `separate(at(function.entry, R(n)), at(function.entry, R(m)))` | `}` |
| g9 plain085__T0pair | `separate(R(m), at(p1, R(n)))` | `separate(at(function.entry, R(n)), at(function.entry, R(m)))` | `}` |
| g9 plain307__T2pair | `separate(R(n), at(p1, R(m)))` | none found | |
| g9 plain317__T3pair | `separate(R(n), at(function.entry, R(m)))` | `separate(R(n), R(m))` | `fold(R(n));` |
| g9 plain367__T1pair | `separate(at(p1, R(n)), at(function.entry, R(m)))` | `separate(at(function.entry, R(n)), at(function.entry, R(m)))` | `}` |
| g9b field035__T1buf | `separate(at(function.entry, l1), memory(d2[0..4]))` | none found | |
| g9b field045__T2q | `separate(memory(*q), at(p2, l1))` | `separate(memory(*q), at(p2, l1))` | `let p3 = statement(3).entry;` |
| g9b field068__T2pair | `separate(l2, at(p1, l1))` | `separate(l1, l2)` | `}` |
| g9b field100__T0buf | `separate(l1, memory(d2[0..4]))` | `separate(l1, memory(d2[0..4]))` | `have m->data == d2` |
| g9b field121__T0buf | `separate(l1, memory(d2[0..4]))` | `separate(l1, memory(d2[0..4]))` | `have m->data == d2` |
| g9b field121__T2pair | `separate(l1, at(function.entry, l2))` | `separate(l1, l2)` | `}` |
| g9b field122__T3buf | `separate(l2, memory(d1[0..4]))` | `separate(l2, memory(d1[0..4]))` | `have n->data == d1` |
| g9b field135__T2pair | `separate(at(p1, l1), at(p1, l2))` | `separate(l1, l2)` | `}` |
| g9b field150__T2buf | `separate(l1, memory(d2[0..4]))` | `separate(l1, memory(d2[0..4]))` | `have m->data == d2` |
| g9b field174__T2buf | `separate(l1, memory(d2[0..4]))` | `separate(l1, memory(d2[0..4]))` | `have m->data == d2` |
| g9b field255__T3pair | `separate(l1, at(function.entry, l2))` | `separate(at(function.entry, l1), at(function.entry, l2))` | `}` |
| g9b field274__T1buf | `separate(l1, memory(d2[0..4]))` | `separate(l1, memory(d2[0..4]))` | `have m->data == d2` |
| g9b field296__T0pair | `separate(l1, at(p1, l2))` | `separate(l1, l2)` | `}` |
| g9b field327__T1pair | `separate(at(p1, l1), l2)` | `separate(at(function.entry, l1), at(function.entry, l2))` | `step();` |
| g9b field377__T3pair | `separate(l1, at(function.entry, l2))` | `separate(at(function.entry, l1), at(function.entry, l2))` | `fold(l2);` |
| g9b field409__T2buf | `separate(l2, memory(d1[0..4]))` | `separate(l2, memory(d1[0..4]))` | `have n->data == d1` |
| g9b field416__T2buf | `separate(at(function.entry, l1), memory(d2[0..4]))` | `separate(at(function.entry, l1), memory(d2[0..4]))` | `have m->data == d2` |
| g9b field482__T3pair | `separate(l2, at(function.entry, l1))` | `separate(l1, l2)` | `}` |
| g9b field496__T3buf | `separate(l1, memory(d2[0..4]))` | `separate(l1, memory(d2[0..4]))` | `have m->data == d2` |
| g9b field562__T2buf | `separate(at(function.entry, l1), memory(d2[0..4]))` | `separate(at(function.entry, l1), memory(d2[0..4]))` | `have m->data == d2` |
| g9b nest010__T1pair | `separate(R(n), at(function.entry, R(m)))` | `separate(at(function.entry, R(n)), at(function.entry, R(m)))` | `}` |
| g9b plain260__T0pair | `separate(R(m), at(p1, R(n)))` | `separate(R(n), R(m))` | `fold(R(m));` |
| g9b plain406__T3pair | `separate(at(function.entry, R(n)), R(m))` | `separate(R(n), R(m))` | `fold(R(m));` |
| g9b split089__T3pair | `separate(at(p1, R(n)), at(p1, R(m)))` | `separate(R(n), R(m))` | `let p1 = statement(3).entry;` |
| g9b split126__T2pair | `separate(R(n), at(function.entry, R(m)))` | `separate(R(n), R(m))` | `fold(R(n));` |
| g9b split543__T3pair | `separate(at(p1, R(m)), R(n))` | `separate(at(function.entry, R(n)), at(function.entry, R(m)))` | `}` |
| g9b split557__T1pair | `separate(R(n), at(function.entry, R(m)))` | `separate(R(n), R(m))` | `}` |
