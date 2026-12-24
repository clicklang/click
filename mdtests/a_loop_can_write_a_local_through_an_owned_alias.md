# A loop can write a local through an owned alias

The loop owns `a[0..1]`, and only a fact says that `a` is `&x`. The loop
forgets `x`, and the invariant says what every pass leaves there.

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
    return a[0];
}
```

```click
verifying "alias.c";

extern int32* same(int32* p) {
    ensures result == p;
}

int32 f() {
    ensures result == 7 or result == 1;
} by {
    step_until(loop(0).entry);
    loop {
        owns a[0..1];
        invariant a[0] == 1 or a[0] == 7;
        invariant 0 <= i and i <= 2;
        decreases 2 - i;
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
