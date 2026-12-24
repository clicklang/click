# A struct argument may not carry a pointer to an ended local into a contract

Passing the struct by value passes the pointer in its field.

```c filename=ended_local_struct_argument.c
struct holder { int *p; };

static int *g(void) {
    int v = 3;
    return &v;
}

int filled(struct holder h) { return h.p != 0; }

int f(void) {
    struct holder h;
    int *p = g();
    h.p = p;
    return filled(h);
}
```

```click
verifying "ended_local_struct_argument.c";

int filled(struct holder h) {
    ensures h.p != 0 implies result == 1;
    ensures h.p == 0 implies result == 0;
}

int f() { ensures result == 1; }
```

```expect
fail: use of a pointer to a local whose lifetime has ended
```
