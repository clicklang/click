# A short branch entry keeps its logical continuation

The empty C arm would need two entry steps in an expanded branch.
The single step in the second proof arm leaves the final return to
the shared continuation.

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
