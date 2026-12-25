# Row 337 (c06c9e81ab on claude/soundness-28-stale-facts, against master 7cd2653e01)

- `g.py BASE,NEW A:B`: random struct copies at index expressions. A native program runs every permitted input and
  checks every partial sum, so `F` means some input leaves the array.
- `c.py BASE,NEW A:B`: casts to `char` and `short` near where they wrap, with claims that are exact and off by one.
- `d.py BASE,NEW [regex]`: hand-written. `F_gr_g2m` is labelled wrongly: Click reads globals without a clause.
- `e.py`: that question on its own. In it, `F` programs with a global read are true.
