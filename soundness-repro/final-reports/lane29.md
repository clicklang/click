# Lane 29 final report (18:20 UTC): reviews and lost true programs

Fixed and merged: 91, 102, 116, 118, 123, 133, 153, 172, 261. Open: 138 (#7757), 212, 216, 226, 265 (#7739).
Routes still open: 83 nested form (lane 16 has it), 8 (two programs saving an address before `realloc`),
198, and #7707's `it(o, -n, n)` (not rerun).
Reviews, no hold: #7737, #7722, #7746 at fb528652 (C only, not the newest head), #7754's join rule at 3566c561,
#7752 at b1f43a93 (refuses imports when any one name is declared differently, even unused), #7750 (lightly).
Suspicion: a function that joins on a view it was given, then trades it for ownership through an `extern`.
Defects accepting nothing false: `7717/T_ps`, `T_psw` ("could not raise the generated statement safety
obligation"); #7752: an `extern` contract for a function the importing file defines is refused as unclassified.
Not verified: worker threads, exceptional exits, project units, most C++ and Rust.
