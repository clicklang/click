# A callee reads the field bytes of a viewed struct

```c filename=t.c
struct s { unsigned char a; int b; };
int h(struct s *p) {
    unsigned char *q = (unsigned char *)(void *)p;
    int r = q[0];
    return r == p->a;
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
pass
```
