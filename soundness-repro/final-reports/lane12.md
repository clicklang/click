# Lane 12 final report (18:45 UTC): loops

Merged: 15 (#7584), 16, 45, 107, 108 (#7609), 105 (#7615), 125, 153, 171 (#7645), #7662, 215 (#7682, repaired by #7697), 251, 258.
Open: 233 (#7766, auto-merge on).
Defects accepting nothing false: exit facts after `do` loops need `otherwise` and the refusal does not say so; `branch` inside a
proof `if` on such a test ("the continuing arm lost its maintenance split"); after a loop is visited again by stepping,
`loop(1).iterations` and `at(loop(1).head, ..)` name the first visit.
Last run on 0807b9c2: 12,787 false claims and 3,583 undefined programs, all refused; 1,040 true verified, 1,542 refused.
Nine negated mdtest claims were accepted, from six tests whose requirements contradict each other.
Not tested: Rust and C++ loops, nightly, `forall` invariants over arrays by generator.
Generators: claude/soundness-12-loop-generator 53cb1622, soundness-tools/.
