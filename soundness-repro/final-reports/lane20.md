# Lane 20 final report (19:10 UTC): axioms and interfaces

Merged: 17 (#7600), 146 (#7632), 196 (#7656), 104 (#7691), 226, 231, 234 (#7721), 238, 261 Rust, 263 (#7734), 277, 279 (#7761).
Open: 283, 284 (#7774, auto-merge on, 79 added lines counting tests).
#7752 on Bitcoin at edd95ed8: 194 pass, 1 newly refused (`pinned_spanreader_read32_verifies_and_replays_both_outcomes_offline`,
nightly: "`SpanReaderRead.click` cannot be imported here").
Patches for the user (sent there as lane20-patches.tar.gz, not pushed; added lines include tests; no full gate on any):
38 and 132 (113 lines; 5 mdtests and 1 example fail because of 38), 48 (one line), 139 (~230, breaks 2 mdtests), 144 partial,
198 (184), 246 (41), 257 (158), 280 (111, about 40 code).
Suspicions: contract pointer `<` has two meanings (eval/operators.rs:2545), `p < p + 1` proved for every `p`; a crates.io dependency
that defines a library symbol is unseen; a project folder passed with `-isystem` counts as a system folder.
Defects accepting nothing false: internal errors for `witness(f(x))`, lambda `i as int32`, a C++ program's own `std::memcpy`,
vector `size()` as an expression; panic at memory_loads.rs:6350; `stdout == 0` cannot be decided.
