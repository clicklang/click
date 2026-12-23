# Lane 24 final report (19:28 UTC): Rust ownership and library

Merged: 49 (#7591), 101 (#7616), 122, half of 170 (#7633), 188 (#7681), rest of 170 (#7735), `Box<T>` (#7749).
Open: #7775, Adler proof repair, CI green, waits for 15 nightly tests.
285 in Rust between two units of one project is still accepted with #7752 at edd95ed8; every other form of 253 and 285 is refused.
Cost since #7737 (Adler loop 2 closer, limit 2,000,000): 1,156,906 before, over the limit after, 1,067,454 with #7775; planning one
member about 2.7 times dearer (85,933 to 235,056). Cause not traced.
Defects: division by zero for an empty struct as `T` with `&mut T` (resource_lowering.rs:714); "scalar cell read kind" panic; internal
errors for two `Vec`s of one name and two `?`; budget runs out on a small generic swap and small `Vec` programs.
Not checked: C++; contracts in library/rust one by one.

Addendum (19:41): #7775 passes 14 of 15; `charon_adler2_small_batch_compute_tools_recheck_original_contract` fails: the expanded
`have` for `val.0[1] == (byte_vec[1] as u32)` in loop 2 stops with "could not lower `rewrite` equality: internal error: elaboration
could not type this C value". Four builds point at #7737 (edd95ed8 with only #7737 reverted expands and replays).
Reproduce: the assembled sidecar with #7775's file, `click expand --claim borrow.click:3703:7 borrow.click`.
