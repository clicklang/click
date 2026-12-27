# Row 360: an opened resource keeps what it published

While `with(r)` is open, `r` stays listed beside its body and kept its read
views after a call took the body. `observe(r)` there also restated the body's
facts.

- `open-views.patch`: superseded. Its third commit lets `observe` accept a body
  held in pieces, which verifies `false/pieces.click`. Use the six-row change,
  which holds this fix with `../six-rows/observe-in-pieces.patch` on top.
- `false/`: every program verifies without the fix and is refused with it.
  `u` reads freed memory and `o1` proves 1 for a function that returns 2. Both
  have every body verified. `F1`, `F2` and `F8_uninit` are lane 2's.
- `true/`: every program verifies with and without the fix.
- `unknown-length/gen.py`: a call leaves bytes of unknown length unwritten while
  the resource is open. Master `422d8c7f02` already refuses every `BAD` one.
