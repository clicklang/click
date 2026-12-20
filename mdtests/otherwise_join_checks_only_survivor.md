# The surviving `otherwise` arm still owes the join fact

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
    requires n >= 0;
    requires n <= 0;
    ensures result == n;
} by {
    loop {
        decreases fuel;
        invariant fuel >= 0;
        maintain by { step(); }
        otherwise {
            have n == 0;
            if n == 0 ensuring { fact n != 0; } then {} else {}
        }
    }
    step();
}
```

```expect
fail: n != 0
```
