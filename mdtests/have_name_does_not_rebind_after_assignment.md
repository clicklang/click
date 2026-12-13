# A fact about a former value cannot prove the same expression now

```c filename=change.c
int change(int x) {
    x = 6;
    return x;
}
```

```click
verifying "change.c";

int32 change(int32 x) {
    requires x == 5;
    ensures result == 6;
} by {
    have five: x == 5;
    step();
    have x == 5 by deduce(five);
    step();
}
```

```expect
fail: `deduce` could not prove the current goal
```
