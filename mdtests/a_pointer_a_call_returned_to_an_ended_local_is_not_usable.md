# A pointer a call returned to an ended local is not usable

`e` is known to be `&l` only by the contract of `id`. The block of `l` has
ended, so `e` has no value to compare (C11 6.2.4p2).

```c filename=t.c
int *id(int *q) { return q; }

int f(void) {
    int *e = 0;
    {
        int l = 1;
        e = id(&l);
    }
    return e == 0 || e != 0;
}
```

```click
verifying "t.c";

int32* id(int32* q) { ensures result == q; }

int32 f() { ensures result == 1; }
```

```expect
fail: use of a pointer to a local whose lifetime has ended
```
