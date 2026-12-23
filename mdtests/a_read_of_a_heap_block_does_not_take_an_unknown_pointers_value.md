# a read of a heap block does not take an unknown pointer's value

`b` and `q` are both at offset 0 of their blocks. That does not make them one
address: `r` is the 2 that `touch` stored, not the 5 stored through `q`.

```c filename=t.c
int *mk(void);
int *any(void);
void touch(int *a);
void release(int *a);
void drop(int *a);

int t(void) {
    int *b = mk();
    int *q = any();
    *q = 5;
    touch(b);
    int r = *b;
    drop(q);
    release(b);
    return r;
}
```

```click
verifying "t.c";

extern int32 *mk() {
    allocates(result, 4);
    produces *result;
}

extern int32 *any() {
    produces *result;
}

extern void touch(int32 *a) {
    owns *a;
    ensures *a == 2;
}

extern void release(int32 *a) {
    consumes allocation(a, 4);
    consumes *a;
}

extern void drop(int32 *a) {
    consumes *a;
}

int32 t() {
    ensures result == 5;
}
```

```expect
fail: b[0]) == 5
```
