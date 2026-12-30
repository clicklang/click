# A loop fills a local struct from viewed memory

The local did not exist when the memory behind the parameters did, so writing it
in the loop cannot change what the function only views. Nothing has to say so,
whether the local was written before the loop or not, and with one view or two.

```c filename=t.c
struct pair { int x; int y; long z; };
int whole(struct pair *q, int n) {
    struct pair l;
    int i = 0;
    while (i < n) {
        l = *q;
        i = i + 1;
    }
    return q->x;
}

int fields(struct pair *q, struct pair *r, int n) {
    struct pair l;
    struct pair *p = &l;
    int i = 0;
    l.x = 0;
    while (i < n) {
        p->x = q->x;
        l.y = r->y;
        i = i + 1;
    }
    return 0;
}

int element(int *q, int n) {
    int v[4];
    int i = 0;
    while (i < n) {
        v[0] = q[0];
        i = i + 1;
    }
    return 0;
}
```

```click
verifying "t.c";
int32 whole(struct pair* q, int32 n) {
    views *q;
    requires 0 <= n;
    ensures result == q->x;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
    }
    step_until(function.exit);
    close();
}

int32 fields(struct pair* q, struct pair* r, int32 n) {
    views *q;
    views *r;
    requires 0 <= n;
    ensures result == 0;
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
    }
    step_until(function.exit);
    close();
}

int32 element(int32* q, int32 n) {
    views q[0..1];
    requires 0 <= n;
    ensures result == 0;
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
pass
```
