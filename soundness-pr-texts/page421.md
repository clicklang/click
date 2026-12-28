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
TOGETHER WITH 380+381 (ca28f209df, gate running), 1,000 random: false refused 214 of 220 (421 alone 136; 380+381 40); correct lost 18 of 224 (421 alone 40; 380+381 0), 30 newly accepted. 6 false left: row 430's loop (2: freed before the loop, the loop forgets it because the pointer sits in a cell it owns). The 18: 11 refused without a field too, 7 = a call viewing a cell while taking a block. Hand sets: 45 of 50 false refused, 97 of 97 correct; 10 of 10 false, 91 of 91 correct.
Lists with all three: 114 of 139 false refused, 0 of 241 correct lost; gate ok on ca28f209df.
HOLD 13:23: loses f(p,q){drop(q)} holding blk(p) whose body owns the block in parts; new hash coming.
3,000 random: all three refuse 644 of 665 false (380+381: 139); lost 63 of 704 (39 refused without a field too, 24 view-a-cell-while-taking-a-block); 380+381 lose 0, gain 88.
Also breaks design/concurrency-composition/shared_log.click (nightly only).
