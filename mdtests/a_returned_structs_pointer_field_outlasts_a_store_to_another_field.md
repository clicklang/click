# A returned struct's pointer field outlasts a store to another field

The store to `h.n` leaves `h.p` as the call made it, holding the address of `x`.
The store through `h.p` then changes `x`, so `f` returns 2.

```c filename=returned_struct_other_field.c
struct h { int *p; int n; };

struct h mk(int *p) {
    struct h h;
    h.p = p;
    h.n = 0;
    return h;
}

int f(void) {
    int x = 1;
    struct h h = mk(&x);
    h.n = 4;
    *h.p = 2;
    return x;
}
```

```click
verifying "returned_struct_other_field.c";

struct h mk(int32* p) {
    ensures result.p == p;
}

int32 f() {
    ensures result == 1;
}
```

```expect
fail: left side evaluated to 2, right side evaluated to 1
```
