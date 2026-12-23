# A callee cannot read padding its caller left unwritten

A whole-object clause asks the caller for the fields only, so the padding
byte `q[1]` may be unwritten. Clang gives 0 here once `h` is inlined.

```c filename=t.c
struct s { char a; int b; };
int h(struct s *p) {
    unsigned char *q = (unsigned char *)(void *)p;
    int r = q[1];
    int k = 0;
    if (r < 128) { k = k + 1; }
    if (r >= 128) { k = k + 1; }
    return k;
}
int f(void) {
    struct s d;
    d.a = 1;
    d.b = 2;
    return h(&d);
}
```

```click
verifying "t.c";

int32 h(struct s* p) {
    views *p;
    ensures result == 1;
}

int32 f() {
    ensures result == 1;
}
```

```expect
fail: read of uninitialized storage
```
