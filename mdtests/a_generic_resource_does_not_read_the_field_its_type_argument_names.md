# A generic resource does not read the field its type argument names

`p->T` is 1. The type argument `Scale` does not turn it into `p->Scale`, which
is 2.

```c filename=sample.c
struct sample { int T; int Scale; };
int set(struct sample* p) { p->T = 1; p->Scale = 2; return 0; }
```

```click
verifying "sample.c";

spec enum Scale { Unit }

resource temperature<T>(p: struct sample*, value: int32) {
    owns *p;
    fact p->T == value;
}

int set(struct sample* p) {
    consumes *p;
    produces temperature<Scale>(p, 2);
} by {
    step_until(function.exit);
    fold(temperature<Scale>(p, 2));
    close();
}
```

```expect
fail: requires p->T == 2
```
