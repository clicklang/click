# A pointer to a union array member reaches its elements

The array member has all four elements, however its address is taken. A
pointer to the scalar member may be compared with one to the array.

```c filename=a.c
union value {
    int x;
    int w[4];
};

void set(int *p);

int through_the_array(union value *a) {
    int *q = &a->w[0];
    q[2] = 1;
    return a->w[2];
}

int through_the_scalar(union value *a) {
    set(&a->x);
    return a->w[0];
}

int same_address(union value *a, int *q) {
    int *r = &a->x;
    return r == q;
}
```

```click
verifying "a.c";

extern void set(int32* p) {
    owns p[0..1];
    ensures *p == 5;
}

int32 through_the_array(union value* a) {
    owns *a;
    ensures result == 1;
}

int32 through_the_scalar(union value* a) {
    owns *a;
    ensures result == 5;
}

int32 same_address(union value* a, int32* q) {
    owns *a;
    requires q == &a->x;
    ensures result == 1;
} by {
    step();
    step();
    have r == &a->x by { close(); }
    step();
    close();
}
```

```expect
pass
```
