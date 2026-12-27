# A loop beside an unwritten piece does not write it

The loop writes `p[0]` only, so `p[5]` is still unwritten after it.

```c filename=a_loop_beside_an_unwritten_piece_does_not_write_it.c
void *memset(void *, int, unsigned long);
void look(const unsigned char *z, int k);
int f(unsigned char *p, int m) { int i; look(p + 1, 4); i = 0; while (i < m) { i = i + 1; memset(p, 0, 1); } return p[5]; }
```

```click
verifying "a_loop_beside_an_unwritten_piece_does_not_write_it.c";
extern void look(uint8* z, int32 k) { requires 0 <= k; views z[0..k]; }
int32 f(uint8* p, int32 m) { requires 0 <= m; requires m <= 9; consumes p[0..5]; consumes uninitialized(p[5..6]); } by { step(); step(); step(); loop { decreases m - i; invariant 0 <= i and i <= m; } step_until(function.exit); }
```

```expect
fail: read of uninitialized storage
```
