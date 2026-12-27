# A call given an abstract owner keeps what the caller wrote

The box may hold any memory given to it, but none the caller still holds. The
caller's own parameter, its local and the cell it lends `both` stay written.

```c filename=t.c
void set(int *p);
void use(int *c);
void both(int *c, int *v);

int f(int *c, int *q) {
    int x;
    q[0] = 7;
    set(&x);
    use(c);
    both(c, &x);
    return x;
}
```

```click
verifying "t.c";

resource cell(p: int32*) {
    owns *p;
}

resource raw(p: int32*) {
    owns uninitialized(*p);
}

abstract resource box(c: int32*);

extern void set(int32* p) {
    consumes uninitialized(*p);
    produces *p;
    ensures *p == 5;
}

extern void use(int32* c) {
    owns box(c);
}

extern void both(int32* c, int32* v) {
    owns box(c);
    owns *v;
    ensures *v == 5;
}

int32 f(int32* c, int32* q) {
    owns box(c);
    consumes uninitialized(q[0..1]);
    produces q[0..1];
    ensures q[0] == 7;
    ensures result == 5;
}
```

```expect
pass
```
