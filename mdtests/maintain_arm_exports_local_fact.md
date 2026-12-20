# A local existential proof contributes its fact at the loop join

```c filename=sample.c
int count_down(int n, int fuel) {
    while (fuel > 0) { fuel--; }
    return n;
}
```

```click
verifying "sample.c";

int32 count_down(int32 n, int32 fuel) {
    requires fuel >= 0;
    ensures result == n;
} by {
    loop {
        decreases fuel;
        invariant fuel >= 0;
        maintain by {
            if n == 0 ensuring { fact exists (i: int32) { i == n }; } then {
                have exists (i: int32) { i == n } by { witness(n); }
            } else {
                have exists (i: int32) { i == n } by { witness(n); }
            }
            let w = obtain(exists (i: int32) { i == n });
            have w == n;
            step();
        }
    }
    step();
}
```

```expect
pass
```
