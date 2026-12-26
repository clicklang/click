# Reads of a viewed array after a free

Testing material, not for merge. Both programs are true. Each frees one block, then stores to `*q`
and compares `a[i] == q` 16 or 64 times, with `views a[0..n]`.

| File | Master e3e13af0e9 | Lane 29's 009127ad56 merged onto it |
|---|---|---|
| `16-reads-of-a-viewed-array-after-a-free.md` | verifies, 35,665 units | verifies, 525,646 units |
| `64-reads-of-a-viewed-array-after-a-free.md` | verifies, 111,205 units | refused, out of budget |
