# Row 400: an open resource counts as held after its body was taken

Both programs are lane 20's. Master `1c95464bd5` accepts both.

- `false/live_with.click`: a call frees the block of an open resource, and the
  freed pointer is then compared. Refused by `../row-360/open-views.patch`.
- `false/sep.click`: an open resource counts as separate from what came out of
  its own body, so `run()` is proved to return 0 and returns 1. Refused by the
  six-row change (`../six-rows/`), whose first commit removes that cause. The
  row 360 patch still accepts it.
- `true/`: correct programs that call into an open body. Master verifies all.


`true/itr.click` observes a body that a call gave back in two pieces. The final
fix refuses it: see `../row-360/false/pieces.click`.
