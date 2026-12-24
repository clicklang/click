Row 309 (lane 11; not re-run by the coordinator). Master 898577e244, new with #7869. Crate `x`, edition 2021, roots x::g and x::f.
`f` is proved to return 5; compiled with rustc -O it returns 0. `ensures result == 6u32` is refused.
