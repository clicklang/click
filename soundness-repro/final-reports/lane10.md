# Lane 10 final report (19:15 UTC): theorems, imports

Merged: 14, 78 (#7585), 118 (#7605), 141, 143 (#7628), 190 (#7658).
For the user:
- #7752 (253, 285) edd95ed8, 695 added lines, changes a documented rule. BREAKS a true Bitcoin proof (`SpanReaderRead32.click`, 194
  pass, 1 fails); refuses more true imports; 285 between two units of one project still open (lane 24: `0 == 1` in Rust). The target
  check copies each sidecar's import closure, faster than linear, no scaling test. NOT recommended as it stands.
- #7738 (249, part of 240) 5a78725e, 129 lines, CI green, lane 22 clear; refuses one valid `extern "C"` form.
- 156 slices 4de47ece90, 103 848b1756cd (now in #7654), 128 90d8a7e713: branches, no PRs. 156 not run in Rust alone.
#7710 at 23c8eba586 accepts a false claim (two instances with equal arguments share a stored pointer); stays a draft.
Defects accepting nothing false: unclassified failures on some C++ link refusals, a sidecar with no `verifying` line, an `extern`
contract for a function the file defines; internal errors for `at(function.entry, P)` in a refinement and a named composite child.
Slices: 15,500 false claims refused and none accepted in an hour; 95,000 theorems earlier.
