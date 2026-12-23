# Lane 22 final report (18:26 UTC): C++ library and dispatch

Merged: #7583, #7613 (36), #7630 (89), #7650, #7663 (90), #7683 (210), #7698 (67, 172, 208), #7712 (237 part 1), #7720 (236, 247a).
Waiting on the user, all merge cleanly with master:
- 237: draft #7729 at 5fe014f5da, 80 lines, CI clean. Recommended.
- 245: claude/soundness-22-own-allocators dcc88e4aff, 14 lines and a docs sentence, no PR; gate passes. A valid program whose
  `operator delete` writes to `x` is proved to return 1 and returns 2. A replacement in an unverified file stays unseen.
- 68: claude/soundness-22-converted-overrides, ~108 lines; needs a merge from master and fresh captures.
- Refresh C++ captures after exporter fixes: claude/soundness-22-capture-identity 39e134a059. Recommended: until then,
  captures made before a fix keep verifying.
- 247(b): measured only, adds 75-91 KB to captures of 71-118 KB and ~40 ms per 1 s export. 235: detect new headers, or document.
Defects accepting nothing false: "expression observer requires a read-only contract" internal error, from `return inc(x) + x;`.
Unconfirmed: `free` of a `new` object; a struct with a 4,096-element array takes over two minutes to copy.
Not verified: nightly beyond C++, `fee_rounding_pattern_*` over 30 s there; `typed` and `ios_failure` profiles; hand-edited captures.
