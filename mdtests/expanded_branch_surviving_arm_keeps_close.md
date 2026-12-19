# A surviving arm checks its written closer before the pending join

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
        step();
    }
    step();
    close();
}
```

```expect
pass
```
