# A loop points a parameter at a local

A local is an object of the type it is declared with, so a pointer parameter may
come round the loop pointing at one of its pointee's type.

```c filename=t.c
struct pair { int x; int y; };
int scalar(int *q, int n) {
    int a = 0;
    int i = 0;
    while (i < n) {
        q = &a;
        i = i + 1;
    }
    return 0;
}

int structure(struct pair *q, int n) {
    struct pair a;
    int i = 0;
    while (i < n) {
        q = &a;
        i = i + 1;
    }
    return 0;
}

int element(int *q, int n) {
    int a[2];
    int i = 0;
    while (i < n) {
        q = &a[1];
        i = i + 1;
    }
    return 0;
}
```

```click
verifying "t.c";
int32 scalar(int32* q, int32 n) {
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

int32 structure(struct pair* q, int32 n) {
    views *q;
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
