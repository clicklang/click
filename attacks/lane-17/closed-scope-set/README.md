# Programs for claims made after a closed scope

`run.sh CLICK_BINARY [JOBS]` prints how many of each set a build accepts.

- `true/`: 283 correct programs that master accepts and `../combined-386-389-379`
  refuses. 211 come from generated sets (`g2` to `g6`), 68 from lane 20 (`l20`).
  Four (`join`) write in the block in one or both arms of a branch.
- `false/`: the 372 false programs of `g4`, `g5` and `g6`. They include bodies that
  grow the resource, swap buffers, or point it at other owned memory.

| Build | true accepted | false accepted |
|---|---|---|
| master 480d04b0b0 | 283 | 191 |
| combined patch on it | 0 | 178 |
| rows 313, 346, 348 and the combined patch, on 31f1eb2458 | 225, none of `join` | 0 |
| all eight rows, `78b56884ce` | 231 | 0 |
| master 7d4cbb6d1c | 278 | 171 |

`lost-ways-round/` has the 48 of `true/` that master 7d4cbb6d1c accepts and `78b56884ce`
refuses, each with a proof that `78b56884ce` accepts. The contracts and C are unchanged.

The 178 use the holes of rows 313, 346 and 348 and are listed in
`false-accepted-by-combined-patch.txt`. The combined patch row was measured before
`join` was added. A repair on that patch alone must not
add to that list.
