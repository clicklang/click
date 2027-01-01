# Blocks that may be empty may share an address

An allocator may give every empty block one address, as Linux's `kmalloc(0)`
does, and `n` may be 0 here.

```c filename=alloc.c
int32 *make(int32 n);
void drop(int32 *p, int32 n);
int32 same(int32 n) {
    int32 *a = make(n);
    int32 *b = make(n);
    int32 r = a == b;
    drop(a, n);
    drop(b, n);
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
int32 same(int32 n) {
    requires n >= 0;
    ensures result == 0;
}
```

```expect
fail: a pointer comparison requires both pointers to be live, or one to be null
```
