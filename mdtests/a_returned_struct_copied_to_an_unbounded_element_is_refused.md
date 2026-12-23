# A returned struct copied to an unbounded element is refused

`p + k` leaves `a` unless `k` is 0, 1 or 2, and the copy writes there. The path
where it leaves the array ends in undefined behavior, so it is not dropped: with
only the other path left, the proof would hold `k <= 2` and `result == 1`, which
`f(5)` contradicts.

```c filename=copy.c
struct s { int x; };
struct s g(void) {
    struct s r;
    r.x = 1;
    return r;
}
int f(int k) {
    struct s a[2];
    struct s *p = a;
    *(p + k) = g();
    if (k == 5) {
        return 0;
    }
    return 1;
}
```

```click
verifying "copy.c";

struct s g() {
    ensures result.x == 1;
}

int32 f(int32 k) {
    ensures result == 1;
}
```

```expect
fail: requires proof excluding pointer arithmetic left the pointed-to object
```
