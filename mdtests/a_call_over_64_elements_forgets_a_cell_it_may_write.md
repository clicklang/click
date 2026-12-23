# A call over 64 elements forgets a cell it may write

A call answers for a run of at most 64 elements slot by slot and for a longer
one at once. Neither way may keep the 2 the caller stored in a cell its callee
owns: `fill` stores 9 there.

```c filename=a_call_over_64_elements_forgets_a_cell_it_may_write.c
void fill(int32 *p) { p[2] = 9; }

int32 f(int32 *p) {
    p[2] = 2;
    fill(p);
    return p[2];
}
```

```click
verifying "a_call_over_64_elements_forgets_a_cell_it_may_write.c";

void fill(int32 *p) { owns p[0..64]; }

int32 f(int32 *p) {
    owns p[0..64];
    ensures result == 2;
}
```

```expect
fail: unclosed goal
```
