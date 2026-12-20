# Logical cases step the program independently

Naming the C condition at its entry leaves this a logical split. The
first step in each arm selects the corresponding edge.

```c filename=early.c
int early(int x) {
    if (x == 0) { return 0; }
    return x;
}
```

```click
verifying "early.c";
int32 early(int32 x) {
    ensures result == x;
} by {
    if at(region(0).entry, x) == at(region(0).entry, 0) {
        step();
        step();
        have result == 0;
    } else {
        step();
    }
    step();
}
```

```expect
pass
```
