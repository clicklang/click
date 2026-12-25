# Programs run against #7710

Not for merging. 1,128 programs: 1,072 marked `T` (a true claim) or `F` (a false claim), and 56
in `p3` and `p4` marked `?`, contracts that view a resource twice or view and own it. The `?`
programs get the same verdict on master and #7710; those accepted are true, or harmless as `R20` is.

- C: `CLICK=<binary> J=4 python3 run.py p1.txt [name ...]` for `p1`..`p9`, `pa`..`ph`.
- C++ and Rust: `CLICK=<binary> EXP=<click-cpp-exporter> CLICK_CHARON=<charon> python3 runx.py x1.txt`
  for `x1`, `x2` (C++), `x3`, `x6`, `x8` (Rust).

Each prints `ACCEPT` or `refuse`, the mark, the name and the first error lines; a name after the
file prints the whole error. `ACCEPT F` is a false accept. Files go to `$OUT` (`/tmp/attack-7710`).
Use absolute paths. The verifier only reads the programs; none is compiled or run.

Expected: `p2` `R17` and `R20` are `ACCEPT F` on master and #7710, and harmless (the leaking form of
`R17` is refused; `R20`'s contract cannot be called or have its body verified). Many `T` programs
probe steps or syntax neither build supports and are refused by both.

Verdicts at bd417b2d9b and master 562cab361a are in `verdicts.txt`.
Verified on master and refused at bd417b2d9b:

| kind | programs |
|---|---|
| parent opened with `with` | `p7` `phT_uu phT_uw phT_wu phT_ww`; `p8` `P_w P_w0` |
| parent with a field, or a `match` arm | `pg` `nm_f nm_m nm_m2 nm_fac nm_s2`; `ph` `unnamed_child`; `pb` `sl_rfT` |
| `ensuring` arms that only write | `pg` `br_ens`; `pc` `E_ens`; `x2` `thT0_0 thT0_1` |
| loop that leaves by `break`, do-while, or owns everything | `pf` `b1_0 b1_1 dw_0 f1_1`; `pe` `brkT_0 brkT_1`; `pc` `E_lp E_lph`; `pd` `l_n_T` |
