# A loop stepped back to its header has no one entry

`*p` is 0 before the loop and 3 when the path returns to the header after a
stepped pass. `loop(0).entry` would name the last arrival, so reading it is
refused.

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
    step();
    have at(loop(0).entry, *p) == 3 by close();
}
```

```expect
fail: `loop(0).entry` names no one state
```
