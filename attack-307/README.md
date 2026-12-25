# Row 307: reads beside an address a call related

Run with `../attack-7710/run.py`; the format is in `../attack-335/README.md`.

- `n307c.txt`: 1,148 programs around `back()`, `ensures result + 2 == u` and
  similar. This set tells #7949 from master.
- `n307d.txt`: repairs for the correct programs #7949 refuses. `eq4`, `eq5` and
  `ms0_5` to `ms3_5` verify.
- `n307.txt`: reads that straddle an unwritten object. Both builds agree.
