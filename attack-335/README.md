# Row 335: borrowed unwritten memory returned lost

`../soundness-patches/row-335.patch` is the fix. Apply it to `443d0b9f7a`
(lane 5's head). Not for merging from here.

Each `.txt` file is a set for `../attack-7710/run.py`: `=== name T|F`, the C,
`---`, the contracts. `F` means Click must refuse it.

    CLICK=path/to/click J=2 python3 ../attack-7710/run.py s1.txt

Labels known to be wrong:

- `v2 pd_cp` (F) only leaves struct padding unwritten, which no caller can
  read after the call (`s5.txt`).
- `z12 unT` and `v9 rd, cd, beside, besidev, tail` (T) return lost bytes under
  `owns uninitialized`, so refusing them is right.

Correct programs the fix refuses, with the repair:

- `memset` of constant length over lost bytes: `instantiate` its `defined`
  promise once per byte (`s2.txt` `msi1`, `msi4`; `s3.txt` `u_lms3`).
- a loop that loses bytes each pass, written only after it: `produces` them
  (`s3.txt` `aft_prod`, `p_doaft`, `p_ne1`, `p_ne3`).
- `memset(a, 0, n)` over lost bytes: no full repair (`s7.txt` `nm_plain`,
  `s8.txt` `nr`, `nrtop`).

Idea, not started: let a quantified `defined` fact count as written for a range
of variable length. `memset(a, 0, n)` could then also meet `produces a[0..n]`,
which master refuses (`s7.txt` `nm_prod`, `nm_prodh`).

Lane 27 and lane 29 also found:

- lost before a loop and written inside it (`n27.txt` `i4`, `n4.txt`): no repair;
  Click cannot use the invariant `0 < i implies defined(p[0])` after the loop.
- a struct with padding lost whole in a loop pass and written field by field:
  the padding is never written. Say `produces *p`.
- `uc(p + i); p[1] = 1;` with `i == 1` known: refused, no repair found.
- `memset` or `memcpy` over a lost `int`: refused; the base refuses it under `owns`.

Lane 29's later set found four more, all refused, none repaired here:

- `V2T_lb`: lost bytes whose length only the facts bound, before a `break`.
- `V3T_one`, `V3T_oneb` and `V2T_def3`: a write known only by a `defined` fact at a loop exit.
- `V5T_109`.

# The contract of a function that may lose the bytes

`../soundness-patches/row-335-pair.patch` goes on top of the fix. It accepts
`consumes uninitialized(r); produces uninitialized(r);`, which the base refuses
as a second spelling of `owns uninitialized(r)`. After the fix they differ.
`pair.txt` tests it. `lp` is refused for a syntax error in the test itself.
Without it, spell the two sides differently (`n26.txt`):
`consumes uninitialized(q[0..4]); produces uninitialized((q + 0)[0..4]);`.
