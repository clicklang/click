# Lane 23 final report: Rust core

Eight false claims, all fixed and merged: 10, 11 (#7581), 79, 80, 117, 131 (#7606), 194 SEVERE (#7668), 254 SEVERE (#7727).
Also merged: 49 (#7591, lane 24's), 164 (#7637), crash fixes #7716 and #7742. In progress: #7759 (queue), #7767 (slowdown).
For the user: should Rust that depends on `cfg!(debug_assertions)` be refused? #7759 documents it.
Defects accepting nothing false: panic on `_Bool` widened to signed 64-bit (`spec/result.rs:761`); `_Bool` arithmetic (`p + b` type
mismatch, `p + (b & 1)` internal error, unprovable obligation for `p + (long)b`, `(_Bool)p` refused though documented); stack
overflow on a 60-byte `b"..."` literal in a debug build; `kernel/primitives/load.rs:185`; first-step `fold` refusal
(`completion.rs:99`); two `?` in one function clash on a generated name; several true Rust claims refused.
Unconfirmed: `q < q + k` is proved for every `q`, 2^64-1 included; no `false` reached from it.
About 230 hand-written Rust programs and about 6,000 random ones: nothing false beyond the rows above.
Not verified: nightly and the repo-wide expansion audit for any of its PRs. Not reached: atomics, Rust that capture refuses.
