# Lane 4 final report (18:36 UTC): C statements

Merged: #7603 (21), #7626 (22, 23), #7653 (24), #7689 (25-28), #7700 (224, 102), #7706 (230), #7715, #7728 (181b), #7719 (232, 74).
Waiting on the user: 265 (#7739 at 31497f43, CI green), 181(a) "fix rcu macro" (ac634133 on claude/soundness-04-c-statements;
conflicts with master, take only that commit and retest). Open design question: 278 with 271 and 130.
233's fix (eb43ec05): 25 programs in true and false form, and 200 random ones, nothing false.
Defects accepting nothing false: "Click could not express the requirement for implicit proof search" on true programs whose
contract bounds `*p` (163 of 600 random ones); "unbound variable" for uninitialized arrays and pointers in inlined code; search
budget on long expressions; nightly `c_named_function_contract_accepts_symbolic_mutable_subrange.md` failed on builds of 09:42 to 13:26 UTC, verifies again on 1f780f94.
Over 10,000 random C programs compared with compilers. Where to look next: contracts called from inlined helpers.
Not reached: `setjmp`, inline assembly, threads. Most fuzzing ran on older masters.
