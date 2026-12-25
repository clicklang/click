# Row 363: a freed pointer used through an equal pointer

`S=dir python3 w.py BINARY [regex]` prints each program's result under gcc and
clang (-O0 to -O3), then Click's answer. `g_w1`, `p_w1`, `r_w1`: Click proves 0
(or 2), gcc -O1 returns -6. `l_*`: the same with a local whose lifetime ended.
`pat.py`: cleanup patterns; `T_` correct, `U_` undefined. `T_adj3`, `T_adj4`,
`T_may`, `T_re` are refused before and after for other reasons.

`probe.patch` (on f643b35419) is for MEASURING ONLY. It walks the whole
equality class of a pointer at every use, which the verifier design forbids.
