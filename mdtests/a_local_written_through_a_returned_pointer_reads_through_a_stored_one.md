# A local written through a returned pointer reads through a stored one

The correct twin of
`a_local_lent_through_a_returned_pointer_is_unwritten_under_a_stored_one.md`:
the element is stored after the call.

```c filename=same.c
void nop(int *d) { }
int *same(int *q) { return q; }
int f(void) {
    int p[2];
    int *h[1];
    h[0] = p;
    int *q = same(p);
    nop(q);
    q[1] = 7;
    return h[0][1];
}
```

```click
verifying "same.c";
void nop(int32* d) { owns uninitialized(d[0..2]); }
int32* same(int32* q) { ensures result == q; }
int32 f() { ensures result == 7; }
```

```expect
pass
```
