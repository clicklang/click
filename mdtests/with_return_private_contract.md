# A finishing return arm still owes the contract

```c filename=private_owed.c
int keep(int x) { return x; }
```

```click
verifying "private_owed.c";

resource slot() { field tag: int32; }
int32 keep(int32 x) {
    owns r: slot();
    ensures result != 1;
} by {
    step_until(function.exit);
    with(r) {
        if x == 1 { finish(); } else {}
        have x != 1;
    }
}
```

```expect
fail: `ensures result != 1` failed
```
