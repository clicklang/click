# A loop that owns an alias of a local cannot keep its old value

The loop owns `a[0..1]`, and only a fact says that `a` is `&x`. Every pass writes
`x`, so `f` returns 7.

```c filename=alias.c
extern int32* same(int32* p);
int32 f(void) {
    int32 x = 1;
    int32* a = same(&x);
    int32 i = 0;
    while (i < 2) {
        a[0] = 7;
        i = i + 1;
    }
    return x;
}
```

```click
verifying "alias.c";

extern int32* same(int32* p) {
    ensures result == p;
}

int32 f() {
    ensures result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        owns a[0..1];
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: writes the local `x` through a pointer the loop head does not know points to it
```
