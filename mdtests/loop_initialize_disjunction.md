# Loop entry can prove a disjunction and check cases for exhaustiveness

The two splits use different comparisons so the first fact cannot discharge
the second exhaustiveness check directly.

```c filename=entry.c
int32 identity(int32 n) {
    while (n != 0) { break; }
    return n;
}
```

```click
verifying "entry.c";

int32 identity(int32 n) {
    requires n >= 0;
    ensures result == n;
} by {
    loop {
        decreases 0;
        invariant n >= 0;
        initialize by {
            have n == 1 or n != 1 by close();
            cases {
                n == 0 => {}
                n != 0 => {}
            }
        }
        maintain by { step(); }
    }
    step();
}
```

```expect
pass
```
