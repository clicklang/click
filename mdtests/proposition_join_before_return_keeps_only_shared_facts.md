# A nested join cannot export a fact proved in just one continuing arm

```c filename=split.c
int32 identity(int32 x) { return x; }
```

```click
verifying "split.c";

int32 identity(int32 x) {
    ensures result == x;
} by {
    have x == x by {
        if x == 0 {
            have x == 0;
        } else {}
        have x == 0;
    }
    step_until(function.exit);
}
```

```expect
fail: could not establish `x == 0`
```
