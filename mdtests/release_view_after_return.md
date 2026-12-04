# Release a produced view on the returned path

```c filename=release_at_return.c
int *first(int *p) { return p; }
int use(int *p) { first(p); return 1; }
int *pick(int *p, int *q, int flag) {
    if (flag) { return first(p); }
    return first(q);
}
```

```click
verifying "release_at_return.c";

int32* first(int32* p) {
    views *p;
    produces view(*p);
    ensures result == p;
}

int32 use(int32* p) {
    owns *p;
    ensures result == 1;
} by {
    step_until(function.exit);
    release_view(*p);
    close();
}

int32* pick(int32* p, int32* q, int32 flag) {
    owns *p;
    owns *q;
} by {
    if flag != 0 {
        step_until(function.exit);
        release_view(*result);
    } else {
        step_until(function.exit);
        release_view(*result);
    }
}
```

```expect
pass
```
