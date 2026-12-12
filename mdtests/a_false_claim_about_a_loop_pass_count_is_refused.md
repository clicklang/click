# A false claim about a loop pass count is refused

An invariant that misstates the pass count fails at the back edge.

```c filename=iter.c
int32 doubled(int32 n) {
    int32 i;
    int32 total;
    i = 0;
    total = 0;
    while (i < n) {
        total = total + 2;
        i = i + 1;
    }
    return total;
}
```

```click
verifying "iter.c";

int32 doubled(int32 n) {
    requires n >= 0 and n <= 1000;
    ensures result == 2 * n;
} by {
    step();
    step();
    step();
    step();
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
        invariant i == iterations;
        invariant total == 3 * iterations;
        maintain by { step(); step(); }
    }
}
```

```expect
fail: to_integer((total as int32)) == (3 * (iterations + 1))` remained open
```
