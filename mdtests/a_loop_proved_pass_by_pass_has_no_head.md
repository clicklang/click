# A loop proved pass by pass has no head

`loop(i).head` names the head a loop's rule introduces. A loop whose passes
are stepped one at a time reaches its head several times, with no one state
to name, so reading it is refused.

```c filename=twice.c
int twice(void) {
    int i = 0;
    while (i < 2) {
        i = i + 1;
    }
    return i;
}
```

```click
verifying "twice.c";
int32 twice() {
    ensures result == 2;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    have at(loop(0).head, i) == 0 by close();
}
```

```expect
fail: no symbolic state was recorded for `loop(0).head`
```
