# An introduced byte alone leaves the observed addition ambiguous

```c filename=check.c
int32 check(uint8 x) { return required(x); }
```

```click
verifying "check.c";

extern int32 required(uint8 x) {
    requires forall (k: uint8) { k == k };
    ensures result == 0;
}

int32 check(uint8 x) {
    ensures result == 0;
} by {
    step() by {
        intro() {
            have type_of(k + 1) == type(uint8);
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: ambiguous arithmetic in `type_of`
```
