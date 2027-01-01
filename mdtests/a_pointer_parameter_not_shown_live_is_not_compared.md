# A pointer parameter that is not shown live is not compared

`a` may be kept from a block that was freed before the call, at the address `q` now
has. GCC 13.3 and Clang 18.1 at `-O2` then return 1 for a caller that they compile
together with `trick`.

```c filename=t.c
int trick(int *a, int *q) {
    int *t = a;
    if (a == q) t = q;
    *q = 1;
    if (a == q) *t = 7; else *q = 7;
    return *q;
}
```

```click
verifying "t.c";

int32 trick(int32* a, int32* q) {
    owns q[0..1];
    ensures result == 7;
}
```

```expect
fail: a pointer comparison requires both pointers to be live, or one to be null
```
