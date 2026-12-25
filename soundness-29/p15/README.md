# Attack on the row 335 fix

Base: 443d0b9f7a (`l5`). Fix: `soundness-patches/row-335.patch` on it (`l3`).
`l3t` is the fix plus `trial-width.patch`, an experiment and not a proposed patch.

- `t.py`: the 314 programs and the runner; `S=<dir with bin/click-l5, ...> python3 t.py l5,l3 [regex]`.
  `F` must be refused, `T` is correct, `K` known open, `L` a loss the patch documents, `Q` unusable.
  A leading `R3`..`R7` is only the round.
- `ms.py`: independent check of the labels. Compiles each program twice with clang,
  with different garbage in what callees drop, and compares the caller's bytes.
  "kept" on an `F` means the chosen arguments took a harmless path.
- `r.all`, `r.ms`: the results.

Every false program the base accepted (100) is refused by the fix. 32 correct ones
are newly refused; the trial gives 12 of them back.
