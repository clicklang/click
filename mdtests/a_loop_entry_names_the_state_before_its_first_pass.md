# During the first stepped pass a loop's entry names the state before it

The path has reached the header once, so `loop(0).entry` and
`statement(2).entry` name that state although `*p` has changed since. After the
pass the exit of the statement before the loop still names it.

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
    have at(loop(0).entry, *p) == 0 by close();
    have at(statement(2).entry, *p) == 0 by close();
    step();
    step();
    have at(statement(1).exit, *p) == 0 by close();
}
```

```expect
pass
```
