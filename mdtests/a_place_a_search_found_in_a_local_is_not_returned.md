# A place a search found in a local is not returned

`find` may find nothing. Once `r` is known not to be null, it is in `a`, which ends
with `g`. GCC can compile such a `return` as null.

```c filename=t.c
int *find(int *a, int n);

int *g(void) {
    int a[3];
    int *r = find(a, 3);
    if (r == 0) return 0;
    return r;
}
```

```click
verifying "t.c";

extern int32* find(int32* a, int32 n) {
    requires 0 < n;
    ensures result == 0 or exists (k: int32) { 0 <= k and k < n and result == a + k };
}

int32* g() { ensures true; }
```

```expect
fail: use of a pointer to a local whose lifetime has ended
```
