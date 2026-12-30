# A pointer a search returned to an ended local is not usable

The contract of `find` does not say where in `a` its result is, but every place
it allows is in `a`, which has ended (C11 6.2.4p2).

```c filename=t.c
int *find(int *a, int n);

int f(void) {
    int *e = 0;
    {
        int a[3];
        e = find(a, 3);
    }
    return e == 0;
}
```

```click
verifying "t.c";

extern int32* find(int32* a, int32 n) {
    requires 0 < n;
    ensures exists (k: int32) { 0 <= k and k < n and result == a + k };
}

int32 f() { ensures 0 <= result; }
```

```expect
fail: use of a pointer to a local whose lifetime has ended
```
