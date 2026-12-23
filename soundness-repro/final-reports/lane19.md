# Lane 19 final report (19:12 UTC): floats, then nightly checks

Merged: #7580, #7671. Nothing found that lets a false claim through.
On d664ac7a: 613 of 615 example, documentation and program tests pass; fact-stability audit 0 failing of 891,635.
Still failing there: `verify_distinguishes_unsupported_callbacks_from_other_termination_failures` ("tactic error", expected
"contract error", probably #7692; nobody assigned); the `rb_replace_node*` pair (#7764, merged since).
The Adler rejection tests may stop before the claim they test; check all of them with #7775.
Not run: expansion and raise-lower audits; any debug-assertion build; anything on the last 16 merges. Tonight's nightly is the first
full check of those. For the user: 18 (NaN bits) and lane 19's D (your own `abs`/`sqrt` believed; see 104).
