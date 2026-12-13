# A fact name keeps its meaning after assignment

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
    have five by close();
    have old(x) == 5 by deduce(five);
    have five and x == 6;
    step();
    have five by close();
}
```

```expect
pass
```
