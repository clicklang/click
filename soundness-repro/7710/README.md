# Programs tried on PR 7710 at ac1a453129

False, must be refused; master e3e13af0e9 refuses them and ac1a453129 verifies them:
`w`, `i` (claim 7; gcc -O2 returns 1 for `w`, run with `m.c`), `f0_*`, `f1_wh`,
`f2v_wh`, `f3_wh`, `f4`, `f6_wh`, `f7_wh`, `two_wh`, `h8_wh`, `cb`.

Correct, verified by master and refused by ac1a453129: `arith`, `j6_wh`, and in
`ordinary/` a1, a3 and a5 in the `none` and `keep` forms.
