# A struct missing an owned piece is not copied

The callee keeps `v.a[3]`, so the pieces left do not cover `v`.

```c filename=pieces.c
struct array { int a[5]; int b; };
int get(int *p) { return *p; }
void keep(int *p) { }
int f(struct array *z) {
    struct array v;
    v = *z;
    keep(&v.a[3]);
    get(&v.a[1]);
    v = *z;
    return 0;
}
```

```click
verifying "pieces.c";

int32 get(int32* p) {
    views *p;
    ensures result == *p;
}
void keep(int32* p) {
    consumes *p;
}
int32 f(struct array* z) {
    views *z;
    ensures result == 0;
}
```

```expect
fail: missing resource fact
```
