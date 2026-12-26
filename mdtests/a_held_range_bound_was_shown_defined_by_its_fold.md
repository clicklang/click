# A held range's bound was shown defined by its fold

`*n + 1` overflows for one value of `*n`. Whoever folded `counted` showed that it
does not, so holding, viewing or opening it owes nothing more.

```c filename=run.c
int look(int *n, int *d) {
    return *n;
}

int peek(int *n, int *d) {
    return *n;
}

int set(int *n, int *d) {
    d[0] = 7;
    return d[0];
}

int make(int *n, int *d) {
    *n = 1;
    return 0;
}

int spin(int *n, int *d, int c) {
    while (c > 0) {
        c = c - 1;
    }
    return 0;
}
```

```click
verifying "run.c";

resource counted(n: int32*, d: int32*) {
    owns *n;
    owns d[0..*n + 1];
    fact 0 <= *n;
    fact *n <= 5;
}

int32 look(int32* n, int32* d) {
    owns counted(n, d);
    ensures result == old(*n);
}

int32 peek(int32* n, int32* d) {
    views counted(n, d);
    ensures result == *n;
}

int32 set(int32* n, int32* d) {
    owns counted(n, d);
    ensures result == 7;
} by {
    unfold(counted(n, d));
    step();
    step();
    fold(counted(n, d));
    step_until(function.exit);
    close();
}

int32 make(int32* n, int32* d) {
    consumes *n;
    consumes d[0..2];
    produces counted(n, d);
}

int32 spin(int32* n, int32* d, int32 c) {
    owns counted(n, d);
} by {
    loop {
        owns counted(n, d);
        decreases c;
        maintain by {
            step();
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
