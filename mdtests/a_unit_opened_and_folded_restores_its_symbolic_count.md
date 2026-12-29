# A unit opened and folded restores its symbolic count

Inside the C branch the proof opens one of `count` units to read `*p` and folds
it back, so it holds `count - 1` beside `1`. Together they are the `count` units
the contract returns. The other proof is left out: the step opens the unit and
the end of the proof folds it.

```c filename=t.c
int first(int *p, int count) {
    if (count > 0) return *p;
    return 0;
}
int first_unwritten(int *p, int count) {
    if (count > 0) return *p;
    return 0;
}
```

```click
verifying "t.c";
resource cell(p: int32*) {
    owns *p;
}
int32 first(int32* p, int32 count) {
    requires 0 <= count;
    owns count of cell(p);
    ensures count > 0 implies result == *p;
} by {
    if (count > 0) {
        unfold(cell(p));
        step_until(function.exit);
        fold(cell(p));
        close();
    } else {
        step_until(function.exit);
        close();
    }
}
int32 first_unwritten(int32* p, int32 count) {
    requires 0 <= count;
    owns count of cell(p);
    ensures 0 == 0;
}
```

```expect
pass
```
