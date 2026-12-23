# Lane 18 final report (18:45 UTC): concurrency

Merged: 109 (#7608), 267 (#7741), #7641 (debug-build crash). In progress: `program::x` half of 127 (#7765, auto-merge on).
#7746 rechecked at 3eae8226: no objection left.
Waiting for the user: 147 SEVERE "require views" (17eb4c1e, about 86 lines); 41 (large; design/forgetting-unheld-memory.md on
claude/soundness-18-concurrency; breaks 22 of 3,932 mdtests and 28 of 296 examples); 42 (small); 18 (NaN); binder named `result`.
Defects accepting nothing false: a leak at a throw with `owns` and `ensures result == 0` gives an internal error; after #7765 a
contract with `program::x` under a binder of `x` gets the wrong reason; override contracts cannot name memory behind a parameter.
Not reached: Rust panics; 273's split in mutex and atomic payloads. Not verified: nightly, clippy, Rust imports for #7741 and #7765.
