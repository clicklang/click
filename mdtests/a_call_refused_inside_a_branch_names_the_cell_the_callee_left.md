# A call refused inside a branch names the cell the callee left

The call is the second statement of the `if` body and its result is assigned,
so its effect point is `statement(0).statement(1).call(resize, 0).effect`. The
pending goal reads the new `*n` there.

```c filename=resize.c
int resize(int *n, int *d);

int f(int *n, int *d, int c) {
    if (c) {
        c = 0;
        c = resize(n, d);
    }
    return c;
}
```

```click
resource cells(n: int32*, d: int32*) {
    owns *n;
    owns d[0..*n];
    fact 0 <= *n;
}

verifying "resize.c";

extern int32 resize(int32 *n, int32 *d) {
    owns cells(n, d);
}

int32 f(int32 *n, int32 *d, int32 c) {
    consumes *n;
    consumes d[0..2];
    requires *n == 0;
    ensures 0 == 0;
} by {
    fold(cells(n, d));
    branch {
        true => {
            step();
            step();
        }
        false => {
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: at(statement(0).statement(1).call(resize, 0).effect, n[0])
```
