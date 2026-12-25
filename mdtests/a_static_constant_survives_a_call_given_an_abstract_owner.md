# A static constant survives a call given an abstract owner

Nothing writes an object defined `const`, so `t` keeps its values whatever
the call was given.

```c filename=t.c
void use(int k);
void use2(int k, int j);

static const int t[3] = {1, 2, 3};

int once(void) {
    use(1);
    return t[1];
}

int same(int i) {
    int a = t[i];
    use(1);
    return t[i] - a;
}

int looped(int n) {
    int i = 0;
    while (i < n) {
        use(1);
        i = i + 1;
    }
    return t[1];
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

int32 once() {
    owns tok(1);
    ensures result == 2;
}

int32 same(int32 i) {
    owns tok(1);
    requires 0 <= i and i < 3;
    ensures result == 0;
}

int32 looped(int32 n) {
    owns tok(1);
    requires 0 <= n;
    ensures result == 2;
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
