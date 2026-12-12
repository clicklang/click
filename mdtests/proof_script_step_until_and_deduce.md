# Stepping to exit before `close()` or `deduce`

Both proofs use `step_until(function.exit)` to reach the return. The first
closes its goal with `close()`. The second uses `deduce` to prove the
postcondition from its two cited bounds and the returned value.

```c filename=identity_value.c
int32 identity_value(int32 x) {
    return x;
}
```

```c filename=checked_index.c
int32 checked_index(int32 i, int32 n) {
    return i;
}
```

```click
verifying "identity_value.c";
verifying "checked_index.c";

int32 identity_value(int32 x) {
    ensures result == x by {
        step_until(function.exit);
        close();
    }
}

int32 checked_index(int32 i, int32 n) {
    requires i >= 0;
    requires i < n;
    ensures in_range: 0 <= i and i < n and result == i by {
        step_until(function.exit);
        deduce(
            i >= 0,
            i < n
        );
    }
}
```

```expect
pass
```
