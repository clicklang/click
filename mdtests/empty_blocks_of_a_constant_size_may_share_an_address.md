# Empty blocks of a constant size may share an address

The call gives the size, and it is 0.

```c filename=alloc.c
int32 *make(int32 n);
void drop(int32 *p, int32 n);
int32 same(void) {
    int32 *a = make(0);
    int32 *b = make(0);
    int32 r = a == b;
    drop(a, 0);
    drop(b, 0);
    return r;
}
```

```click
verifying "alloc.c";

extern int32* make(int32 n) {
    requires n >= 0;
    allocates(result, n);
}
extern void drop(int32* p, int32 n) { consumes allocation(p, n); }
int32 same() { ensures result == 0; }
```

```expect
fail: a pointer comparison requires both pointers to be live, or one to be null
```
