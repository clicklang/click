# A quotient of a stored cell is not the old one

The store makes `*p / 2` be 4, so `tok(3)` is not the resource promised.

```c filename=q.c
int f(int *p) {
    *p = 8;
    return 0;
}
```

```click
verifying "q.c";

abstract resource tok(k: int32);

int32 f(int32* p) {
    owns *p;
    consumes tok(3);
    produces tok(*p / 2);
} by {
    step_until(function.exit);
    have *p / 2 == 4;
}
```

```expect
fail: missing resource fact `owns tok(at(<state A>, p[0]) / 2)`
```
