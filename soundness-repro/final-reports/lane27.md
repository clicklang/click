# Lane 27 final report (18:47 UTC): arithmetic in the verifier

Merged: 98 (#7602), 163 (#7634), 218 and 221 (#7708), 252 (#7724), 272 (#7756), crash fix #7675. 228 went to lane 14.
Open: #7769, `arithmetic operand` panic, auto-merge on.
Defects accepting nothing false: an `owns` range at an offset costs time linear in its length; segfault and memory exhaustion on huge
ranges; internal errors for `owns p[-2147483648..1]`, quantity overflow and `fold` before the first `step()`; `owns p[-2147483646]`
prints as `p[2147483650]`; `(p - i) + i == p` with only a bound on `i` refused; compound assignment to a bit-field refused;
`malloc(n*4u)` refused ("type mismatch"); `(p as (void *)) - i` against a `char *` step refused.
Unconfirmed: address words are modulo 2^64 while offsets are exact integers (35, for the user).
About 10,000 generated claims. Not reached: C++ layouts with virtual bases, Rust 128-bit arithmetic, targets other than 64-bit Linux.
Not verified: nightly for any of its PRs; 272's reproduction on merged master (the mdtests carry it); #7756 in a release build.
