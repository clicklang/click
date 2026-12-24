# A predicate or pure function does not see a write to a second block

Accepted on master 69dcb9fbf2. A predicate or function application names, for
each pointer argument, the version of the block that argument points into. Its
body can read through a second pointer into another local, static or heap block.
A write there leaves the application the same term, so a fact about the old
bytes becomes a fact about the new ones.

| File | Form | Expected | Master |
| --- | --- | --- | --- |
| `y0.click` | predicate, local array of pointers to a local; `z.c` returns 1 | refuse `result == 7` | accepts |
| `xa.click` | predicate, local struct with a pointer member | refuse | accepts |
| `xd.click` | predicate, pointer to a static | refuse | accepts |
| `p0.click` | pure function | refuse | accepts |
| `k6.click` | predicate whose body is `separate(vec(v), ...)` | refuse | accepts |
| `z0.click` | control, true claim | verify | verifies |
| `z5.click` | control, the read stated directly after the write | refuse | refuses |
| `k4.click` | control, the separation stated directly after the write | refuse | accepts (row 72) |

`k6.click` is also accepted with the row 72 change, which refuses `k4.click`.
