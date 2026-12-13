# An implication keeps its original antecedent after assignment

```c filename=change.c
int change(int x, int y) { x = 0; return y; }
```

```click
verifying "change.c";

int32 change(int32 x, int32 y) {
    requires x > 1;
    requires x > 0 implies y > 2;
    ensures result > 2;
} by {
    have h: x > 0 implies y > 2;
    step();
    apply(h);
    step();
}
```

```expect
pass
```
