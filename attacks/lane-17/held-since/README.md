# Facts about a resource that stays held (#72, gentler rule)

Checked with `claude/soundness-17-resource-moments` at dc2de94b.

- `h*F`, `k1F`, `k1bF`: false or unprovable claims after the resource may have
  changed (refold, either branch arm, loop, call). All are refused, and the
  matching `*C` file without the claim verifies, so the refusal is of the claim.
  Exceptions: `h5d*` and `h5e*` are refused with or without the claim, on
  master too, because their loop exits cannot be joined.
- `g1`, `g6` to `g9`, `k2*`, `k3*`: true, and verify.
- `k4*`: refused on master too, for an unrelated loop-head obligation.
- `che9`: `che8` with the missing `decreases`; its loop calls a function that
  takes and returns the resource, so the plain invariant is refused.

`interface-join/`: branches joined with `ensuring`. `p*T` are true and verify;
`q*F` claim a separation after a change and are refused; `q*C` are the same
programs without the claim and verify.

Since master 190abfb532 (row 296), `h4C` and `h4F` are refused on master too:
their loop lengthens `vec(n, d)` and so does not return to its head. Use
`../loop-swaps-lengths/` for a changed length in a loop. `h5b` runs its loop
once and shows little.
