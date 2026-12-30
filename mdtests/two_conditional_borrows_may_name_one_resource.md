# Two conditional borrows may name one resource

Each clause lends `*p` under its own condition. The call takes it once, and the
caller gets it back once.

```c filename=t.c
void update(int *p, int mode);
int one(int *p) { update(p, 1); *p = 4; return *p; }
int two(int *p) { update(p, 2); *p = 5; return *p; }
void neither(int *p) { update(p, 0); }
```

```click
verifying "t.c";

extern void update(int32 *p, int32 mode) {
    if mode == 1 {
        owns *p;
    }
    if mode == 2 {
        owns *p;
    }
}

int32 one(int32 *p) {
    owns *p;
    ensures result == 4;
}

int32 two(int32 *p) {
    owns *p;
    ensures result == 5;
}

void neither(int32 *p) {
    ensures true;
}
```

```expect
pass
```
