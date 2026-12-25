# Row 351: bounds taken from an equality with a member

Patches row-350 + row-351 of d5d08857ab on 6908dc0935. Columns in `results.txt`:
before row 350 (ed28584d6d), row 350 alone, both. `random.txt`: row 350, both.
`a.py BASES [regex]` holds the hand-written programs; `rq.py BASES lo:hi` the
random ones (it imports `../p18/rn.py`). `rq` numbers 0-699 write `char` with
the wrong signature and are partly vacuous; 700-899 do not.

- Labels to read with care: many `T_s`, `T_c`, `T_n`, `T_x` programs share
  their contract with an `F` one, so refusing them is right. `F_t_*_z1` are
  correct: `views n->z[0..1]` makes the caller hold the whole member.
  `Tq_*` with offset 0 may state a claim that is false.
- `F_pf_*`, `F_pg_*`, `F_f[xyz]_*`, `F_t_cons*`: a freed pointer used through an
  equal pointer. Accepted on master too; not row 351.
