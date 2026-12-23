# Lane 26 final report (19:07 UTC): differential fuzzing

Merged: 91 (#7597), 174 (#7640), 186 (#7661), 202 (#7680, repaired by #7709), 225 and most of 248 (#7722). Queue: 259 (#7762, 378aa9f5).
For the user: 168 (pointer crosses rows of a 2-D array, low), 150 (with 7).
Defects accepting nothing false: a single-file Rust project refuses `Box::new` of a struct; panics on `&s->a[1][1]`, on a local
`static const _Bool v[1] = {-1}`, on a struct assignment from `?:`. Cost of #7762: one true mutex claim needs an extra `have` step.
Suspicions: a call that exits by throwing passes on only its own writes, not mutex-protected memory; `consumes allocation(p, 4)` with
`owns authority(tok(p))` may hand back a freed block's authority, which matters once 8 is closed; `count` as a measure untested.
Mutation: 2,971 mdtests with an injected C error, 426 still verify, about 25 read, 400 never read.
Its library-test results before 18:34 came from a stale build; CI ran everything on clean builds.
