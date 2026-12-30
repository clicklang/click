# A false fact is not established through a second name of its pointer

The loop leaves `st(a)` unfolded, so its fact is checked where the pass ends. The pass
stored 2, which the fact excludes. Spelling `a` as the equal `c` does not help: the fact
holds a `fold`, which that rewrite refuses.

```c filename=t.c
void f(int *a, int n, int *c) {
    int i = 0;
    while (i < n) {
        a[0] = 2;
        i = i + 1;
    }
}
```

```click
verifying "t.c";

resource st(a: int32*) {
    owns a[0..1];
    fact a[0] != (0..2).fold(0, |acc, k| { acc + 1 });
}

void f(int32* a, int32 n, int32* c) {
    requires n >= 0;
    requires a == c;
    owns st(a);
} by {
    step();
    step();
    loop {
        owns st(a);
        invariant 0 <= i and i <= n;
        decreases n - i;
        maintain by {
            unfold(st(a));
            step();
            step();
            step_until(loop(0).back_edge);
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: loop state join changes resource ownership
```
