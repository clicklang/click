# a pointer past every piece is not passed on

The facts put `a + 6` outside the piece written over `a`, and no other piece
holds it either. Forming it is undefined, though the call takes no memory
there.

```c filename=a_pointer_past_every_piece_is_not_passed_on.c
void tail(int *c);
void touch(int *c, int n);

int passed(int *a, int i) {
    tail(a + i);
    touch(a + 6, 0);
    return 0;
}
```

```click
verifying "a_pointer_past_every_piece_is_not_passed_on.c";

extern void tail(int32* c) { consumes c[0..2]; produces c[1..2]; }
extern void touch(int32* c, int32 n) { requires 0 <= n; owns uninitialized(c[0..n]); }

int32 passed(int32* a, int32 i) {
    requires i == 3;
    consumes a[0..5];
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
