# Lane 25 final report (18:27 UTC): execution proofs

Merged: 9 (#7579), 133 (#7614), deadlock (#7629), 183 (#7649), 201 (#7670), 213 (#7686), 223 (#7699), 203 (#7723), 243 and 260 (#7737).
Waiting: 273 and 276 in #7754 (approved by the user, CI green at bfd4da9e20, still a draft: its permission check refused
"mark ready + auto-merge"). User decisions: 219 (claude/soundness-25-hidden-names), 72, 82, 195.
Defects accepting nothing false: `forall_viewable_range.md` failed on master (#7604) when last run; raw internal messages for
`branch` with a finishing arm after a loop that can return, `with(..){ step(); loop }`, a tactic header `views cur(p); owns *q`,
`views g;` on a parameter hiding a global; release panic at reasoning/substitution.rs:746; `click expand` output that does not
verify when a premise is named by a hidden variable; docs say a tactic application proves its arguments' evaluation
obligations, but `1 / 0` and `p[5]` owe none; true facts about `loop(0).head` after a loop with `break` are refused.
Not verified: C++ and Rust with these view clauses, scripts/check.sh and nightly for #7754.
