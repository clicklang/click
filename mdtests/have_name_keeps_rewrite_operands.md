# A rewrite from a captured equality uses the original operands

```c filename=change.c
int change(int x, int y) {
    x = 6;
    return x;
}
```

```click
verifying "change.c";

int32 change(int32 x, int32 y) {
    requires x == y;
    ensures result == 6;
} by {
    have same: x == y;
    step();
    have to_integer(old(x)) + 1 == to_integer(y) + 1 by deduce(same);
    step();
}
```

```expect
pass
```
