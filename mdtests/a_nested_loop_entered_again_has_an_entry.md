# A nested loop entered again has an entry

Each pass of the outer loop enters the inner one anew. In the second outer
pass, `loop(1).entry` names the state before the inner loop's passes of that
pass, where `j` is 1.

```c filename=nested.c
int nested(void) {
    int j = 0;
    int i = 0;
    while (i < 2) {
        j = i;
        while (j < 1) {
            j = j + 1;
        }
        i = i + 1;
    }
    return i;
}
```

```click
verifying "nested.c";
int32 nested() {
    ensures result == 2;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    have at(loop(1).entry, j) == 0 by close();
    step();
    step();
    step();
    step();
    step();
    step();
    have at(loop(1).entry, j) == 1 by close();
}
```

```expect
pass
```
