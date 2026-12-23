# A store through an owned alias does not keep the local's old value

`same` returns its argument and the ownership of `x`, so `a[0] = 7` writes `x`
and `f` returns 7. The resource that permits the store names `a`, not `x`.

```c filename=alias.c
extern int32* same(int32* p);
int32 f(void) {
    int32 x = 1;
    int32* a = same(&x);
    a[0] = 7;
    return x;
}
```

```click
verifying "alias.c";

extern int32* same(int32* p) {
    consumes p[0..1];
    produces result[0..1];
    ensures result == p;
    ensures result[0] == old(p[0]);
}

int32 f() {
    ensures result == 1;
}
```

```expect
fail: left side evaluated to 7, right side evaluated to 1
```
