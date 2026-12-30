# A conditional view is lent only when its condition holds

A call with a null pointer lends nothing. One with a pointer lends its range.

```c filename=t.c
int peek(const int *p, int n);
int with(const int *p, int n) { return peek(p, n); }
int without(void) { return peek(0, 3); }
```

```click
verifying "t.c";

extern int32 peek(const int32 *p, int32 n) {
    requires 0 <= n;
    if p != 0 {
        views p[0..n];
    }
    ensures 0 <= result;
}

int32 with(const int32 *p, int32 n) {
    requires 0 <= n and p != 0;
    views p[0..n];
    ensures 0 <= result;
}

int32 without() {
    ensures 0 <= result;
}
```

```expect
pass
```
