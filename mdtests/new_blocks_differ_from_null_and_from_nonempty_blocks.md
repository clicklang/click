# New blocks differ from null and from nonempty blocks

Two blocks of four bytes have different addresses, whether the contract or the
call gives the size. A block that may be empty is still not null.

```c filename=alloc.c
int32 *make(int32 n);
int32 *cell(void);
void drop(int32 *p, int32 n);
int32 same(void) {
    int32 *a = cell();
    int32 *b = cell();
    int32 r = a == b;
    drop(a, 4);
    drop(b, 4);
    return r;
}
int32 same_made(void) {
    int32 *a = make(4);
    int32 *b = make(4);
    int32 r = a == b;
    drop(a, 4);
    drop(b, 4);
    return r;
}
int32 is_null(int32 n) {
    int32 *a = make(n);
    int32 r = a == 0;
    drop(a, n);
    return r;
}
```

```click
verifying "alloc.c";

extern int32* make(int32 n) {
    requires n >= 4;
    allocates(result, n);
    produces uninitialized(result[0..1]);
}
extern int32* cell() {
    allocates(result, 4);
    produces uninitialized(result[0..1]);
}
extern void drop(int32* p, int32 n) {
    consumes allocation(p, n);
    consumes uninitialized(p[0..1]);
}
int32 same() { ensures result == 0; }
int32 same_made() { ensures result == 0; }
int32 is_null(int32 n) {
    requires n >= 4;
    ensures result == 0;
}
```

```expect
pass
```
