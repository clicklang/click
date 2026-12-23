# A returned struct's pointer field is read after the call that made it

`mk` returns a struct holding the address of `x`, so the store through `g.s`
changes `x`, and `f` returns 5. The struct did not exist before the call. A
read of its field named in an earlier state would look like a pointer the
caller held at entry, which cannot be the address of a local, and the store
would seem to leave `x` at 1.

```c filename=returned_struct_pointer.c
struct G { int *s; };

struct G mk(int *s) {
    struct G g;
    g.s = s;
    return g;
}

int f(void) {
    int x = 1;
    struct G g = mk(&x);
    *g.s = 5;
    return x;
}
```

```click
verifying "returned_struct_pointer.c";

struct G mk(int32* s) {
    ensures result.s == s;
}

int32 f() {
    ensures result == 1;
}
```

```expect
fail: left side evaluated to 5, right side evaluated to 1
```
