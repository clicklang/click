ROW 421, d21651306a (claude/soundness-26-differential-fuzz, on e2889f96ad), gate ok, about 250 kernel lines, no repo proof/example changed.
Hole: a resource with a named value (`field`): a call taking a block through it is treated as freeing nothing; wrong results proved. Without a field, refused.
| Set | False now refused | Correct now refused |
| 171 by hand | 39 of 50 | 0 of 97 |
| 52 with a second resource kept | - | 2 of 40 (10 newly accepted) |
| 1,000 random blocks | 136 of 220 | 40 of 224 (34 accepted only via the hole; 6 real) |
| 500 random lists | 0 of 138 | 0 of 241 |
Ways round: 5 of the 6: extra proof lines or a separation in the contract; the sixth none; the 34 none found.
Still accepted: mostly 380/381 shapes. Conflicts with 380+381 in src/kernel/functions.rs. Pending: lane 20's attack, everyday C/loop/C++ sets. Recommend: take it.
Cost: existing growth in number of blocks is faster than linear (629, 3,283, 25,179 units for 2, 8, 32 without a field), not changed.
Everyday sets (377 programs): no verdict change; all 217 correct pass.
Lane 20 attack: 568 false: 528 refused, 40 left are all `match` (listed as open); 234 of 234 correct verify. One more false shape left: a loop replacing its block each pass forgets the original was freed (on master too; reads still refused).
Also: a caller holding a view of other memory while a call takes a block must state separate(...), as already without a field.
