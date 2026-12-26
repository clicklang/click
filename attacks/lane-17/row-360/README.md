# Row 360: an opened resource keeps what it published

While `with(r)` is open, `r` stays listed beside its body and kept its read
views after a call took the body. `observe(r)` there also restated the body's
facts.

- `open-views.patch`: the fix, two commits on master `1c95464bd5`, with nothing
  else needed. Apply it with `git am`; the resulting tree is
  `d9cfa5b00afa7b0aedab35d376a9b54e61a3e92e`. Not gated yet.
- `false/`: every program verifies without the fix and is refused with it.
  `u` reads freed memory and `o1` proves 1 for a function that returns 2. Both
  have every body verified. `F1`, `F2` and `F8_uninit` are lane 2's.
- `true/`: every program verifies with and without the fix.
- `unknown-length/gen.py`: a call leaves bytes of unknown length unwritten while
  the resource is open. Master `422d8c7f02` already refuses every `BAD` one.
