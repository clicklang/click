# Each smart `have` in a loop initializer expands where it was written

The two facts below establish the invariants in reverse declaration order.
Both steps keep their own expansion sites. The implicit closer uses their
results to finish the joint goal. The separate `maintain by close();` asks
Click to prove one iteration.

```c filename=loop_initialize_smart_have_per_invariant.c
int spin(int n) {
    int i;
    i = 0;
    while (i < n) {
        i = i + 1;
    }
    return i;
}
```

```click
verifying "loop_initialize_smart_have_per_invariant.c";

int spin(int n) {
    requires n >= 0;
    ensures n >= 0;
} by {
    step();
    step();
    loop {
        decreases n - i;
        invariant i >= 0;
        invariant i <= n;

        initialize by {
            have i <= n;
            have i >= 0;
        }
        maintain by close();
    }
    step();
    close();
}
```

```expect
pass
```
