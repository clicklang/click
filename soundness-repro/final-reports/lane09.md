# Lane 9 final report (18:50 UTC): logic and binders

Merged: #7586, #7610 (two findings), #7636, #7666, #7695 (regression repair). 244 part A: #7732.
For the user: 244 part B, `defined(&q->c)` (undefined program verifies; the strict rule breaks rbtree_size_recompute_model.click);
239 (claude/soundness-09-viewable-claims, lane 15); binders named `result` (claude/soundness-09-result-names 6db93ee4ef, 126 lines,
lane 1): some `have` failures and fold, lambda, let and match binders still print `binder(N)`.
Overclaims not exploited: `defined(p + i)` is always true (25 mdtests need it); `ensures defined(q - &q[-1])` for non-null `q`.
Unconfirmed: `proposition_contains_liveness_claim` and seven other validators compare names by spelling;
`proves_exists_from_facts` (proposition_reasoning.rs:827) takes a 32-bit witness for a narrow binder without a range check.
Defects: kernel panic on a conditional with an `int32` fold in one arm (kernel_term/machine.rs:384); hang on `enumerate()` with
`j < j` in the guard; three internal errors; the reference is wrong on mixed-sign comparisons without arithmetic.
Not verified: 127 on its own branch had only `cargo check` and rustfmt; 239 ran on c93806a2b4; no nightly, clippy or fact-stability audit.
