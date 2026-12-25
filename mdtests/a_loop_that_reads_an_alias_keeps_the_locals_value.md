# A loop that only reads an alias keeps the local's value

The loop reads `x` through `a` and writes other memory, so `x` keeps its value
with no invariant about it.

```c filename=alias.c
extern int32* same(int32* p);
int32 f(int32* m) {
    int32 x = 1;
    int32* a = same(&x);
    int32 i = 0;
    while (i < 2) {
        m[i] = a[0];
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

int32 f(int32* m) {
    owns m[0..2];
    ensures result == 1;
} by {
    step_until(loop(0).entry);
    loop {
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
