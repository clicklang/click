# A loop statement stepped back to its header has no one entry

`statement(2)` is the loop, so its entry is the header too. The pass has ended
here and the next has not started; the name is refused already.

```c filename=twice.c
int twice(int *p) {
    *p = 0;
    int i = 0;
    while (i < 2) {
        i = i + 1;
        *p = 3;
    }
    return i;
}
```

```click
verifying "twice.c";
int32 twice(int *p) {
    owns p[0..1];
    ensures result == 2;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    have at(statement(2).entry, *p) == 3 by close();
}
```

```expect
fail: `statement(2).entry` names no one state
```
