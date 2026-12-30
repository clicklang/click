# A loop that fills a local struct forgets its old value

The loop may write `l.x` from the viewed `*q`, so `l.x` is not known to be `5`
after it.

```c filename=t.c
struct pair { int x; int y; long z; };
int f(struct pair *q, int n) {
    struct pair l;
    int i = 0;
    l.x = 5;
    while (i < n) {
        l.x = q->x;
        i = i + 1;
    }
    return l.x;
}
```

```click
verifying "t.c";
int32 f(struct pair* q, int32 n) {
    views *q;
    requires 0 <= n;
    ensures result == 5;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: checked outcome `close` search did not retain a complete proof
```
