# Lane 3 final report (19:01 UTC): C expressions

Merged: 4, 5 (#7587), narrow truth (#7612), 53, 81 (#7635), 6, 152 (#7651), 13 (#7673), 266 (#7743).
In progress: 216 and the 13 follow-up (#7688, in the queue), 233 (#7766, auto-merge on). 233 needs no loop: `put(p, 8)` through an
inlined helper on a local that is 3 proves 3, C returns 8.
For the user: 7 with 75 and 150, and 52 (branch evaluation-order, faf2eaef, 455 lines); no wrong output seen for any of them.
True programs refused: #7688 newly refuses a label before a call inside a statement expression (repair: label-checks 8350c813, 11
lines, no PR, no gate); #7766 newly refuses a loop calling an inlined setter through a pointer that only a contract put there;
`int o = *p; *p = 7; *p = o;` in an inlined callee; 12 float programs. Crash: "unsupported written UInt64 argument".
Not tested: long double, _Complex, VLAs, order of volatile accesses. Not verified: nightly for any PR.
