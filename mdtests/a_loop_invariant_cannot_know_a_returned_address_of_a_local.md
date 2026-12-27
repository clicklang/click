# A loop invariant cannot know the returned address of a local

GCC makes `p` null in the loop, so `f` returns 0 there.

```c filename=t.c
static int *g(void) {
    int v = 3;
    return &v;
}

int f(int n) {
    int x = 1;
    int *p = &x;
    int i = 0;
    while (i < n) {
        p = g();
        i = i + 1;
    }
    return p != 0;
}
```

```click
verifying "t.c";

int f(int n) {
    requires n >= 1 and n <= 9;
    ensures result == 1;
} by {
    step(); step(); step(); step(); step(); step();
    loop {
        decreases n - i;
        invariant i >= 0;
        invariant i <= n;
        invariant p != 0;
    }
}
```

```expect
fail: closure body did not prove every invariant obligation
```
