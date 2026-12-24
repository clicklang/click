# a read of a heap block beside an unknown pointer's store

The true twin of
[`a_read_of_a_heap_block_does_not_take_an_unknown_pointers_value.md`](a_read_of_a_heap_block_does_not_take_an_unknown_pointers_value.md).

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
    ensures result == 2;
}
```

```expect
pass
```
