# An introduced byte still checks the range of each literal

```c filename=check.c
int32 check(uint8 x) { return required(x); }
```

```click
verifying "check.c";

theorem witness<T>(a: T, b: T) { ensures a == a; }

extern int32 required(uint8 x) {
    requires forall (k: uint8) { k == k };
    ensures result == 0;
}

int32 check(uint8 x) {
    ensures result == 0;
} by {
    step() by {
        intro() {
            apply(witness(256 - 1, k));
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: `256` is not a value of uint8
```
