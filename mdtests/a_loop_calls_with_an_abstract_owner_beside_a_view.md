# A loop calls with an abstract owner beside a view

The loop's calls may change what `tok(1)` holds, or nothing at all. Neither
reaches the viewed `p[0..n]`: the function holds the owner and the view apart.

```c filename=t.c
void use(int k);
void use2(int k, int j);
void nop(void);

int read(const int *p, int n) {
    int i = 0;
    int e = 0;
    while (i < n) {
        use(1);
        e = p[i];
        i = i + 1;
    }
    return 0;
}

int first(const int *p, int n) {
    int i = 0;
    while (i < n) {
        use(1);
        i = i + 1;
    }
    return p[0];
}

int idle(const int *p, int n) {
    int i = 0;
    int e = 0;
    while (i < n) {
        nop();
        e = p[i];
        i = i + 1;
    }
    return 0;
}
```

```click
verifying "t.c";

abstract resource tok(k: int32);

extern void use(int32 k) {
    owns tok(k);
}

extern void use2(int32 k, int32 j) {
    owns tok(k);
    owns tok(j);
}

extern void nop() {
    ensures true;
}

int32 read(const int32* p, int32 n) {
    owns tok(1);
    views p[0..n];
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

int32 first(const int32* p, int32 n) {
    owns tok(1);
    views p[0..n];
    requires 1 <= n;
    ensures result == old(p[0]);
} by {
    step_until(loop(0).entry);
    loop {
        decreases n - i;
        invariant 0 <= i and i <= n;
    }
    step_until(function.exit);
    close();
}

int32 idle(const int32* p, int32 n) {
    owns tok(1);
    views p[0..n];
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
