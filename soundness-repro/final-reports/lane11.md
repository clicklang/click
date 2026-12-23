# Lane 11 final report (18:27 UTC): termination and induction, second reviewer

Merged: #7595, #7623, #7648, #7669 (204), #7692 (124, 55, 111), #7701, #7745 (268); 250 (in #7713).
Waiting on the user: 264 (#7758: CI nearly done, library suite passes); 142 and 211 (endless recursion through callbacks
proves `0 == 1`; fix ready, ~300 lines, local branch claude/soundness-11-hp, 11,401 tests pass); 217 (large, no fix); 35, 52.
#7750 costs: a generic `T*` theorem that also takes a `Resource` cannot be applied at `int32*`.
Defects accepting nothing false: stack overflow for an uncontracted static helper recursing inside `?:`; divide by zero at
resource_lowering.rs:714 (generic Rust at `&mut Marker`); #7705: capacity 1000000000 crashes at load.rs:185; a true program
refused when `fold(R(..)[..])` is the first step (completion.rs:99); plain refusals printed as "internal error", e.g.
`allocates(result, n * 2)` with an int32; a spec-function recursion error can point at another function's line.
Not verified: clippy and nightly on #7758 and the callback fix.
