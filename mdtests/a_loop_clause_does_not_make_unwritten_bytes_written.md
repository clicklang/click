# A loop clause does not make unwritten bytes written

The function holds `p` as `uninitialized(...)`. The loop declares `owns p[0..n]`,
which names the bytes the loop holds and claims them written only where the
state before the loop shows it.

```c filename=a_loop_clause_does_not_make_unwritten_bytes_written.c
int f(int *p, int n) { int i; i = 0; while (i < n) { i = i + 1; } return p[0]; }
```

```click
verifying "a_loop_clause_does_not_make_unwritten_bytes_written.c";
int32 f(int32* p, int32 n) { owns uninitialized(p[0..n]); requires 0 < n; requires n <= 1000; } by { step(); step(); loop l { decreases to_integer(n) - to_integer(i); invariant 0 <= i and i <= n; owns p[0..n]; initialize by close(); maintain by { step(); close(); } } step(); close(); }
```

```expect
fail: read of uninitialized storage
```
