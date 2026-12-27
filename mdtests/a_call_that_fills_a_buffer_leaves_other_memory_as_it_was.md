# A call that fills a buffer leaves other memory as it was

The buffer has a length known only at the call, and the caller keeps what it
holds beside it: a global's value, that `*a` was written, and a resource. A
second call that leaves the buffer unwritten again changes none of it either.

```c filename=calls.c
int t;
void fill(unsigned char *u, unsigned long n);
void spoil(unsigned char *u, unsigned long n);
void drop(int *d);
int global_kept(unsigned char *u, unsigned long n) { t = 39; fill(u, n); return t; }
int spoiled_again(unsigned char *u, unsigned long n) { t = 39; fill(u, n); spoil(u, n); return t; }
int still_written(int *a, unsigned char *u, unsigned long n) { fill(u, n); u[0] = 4; drop(&t); drop(a); return 0; }
int resource_kept(int *vn, int *vd, unsigned char *u, unsigned long n) { fill(u, n); *vn = 1; return 0; }
```

```click
verifying "calls.c" as file;

resource vec(n: int32*, d: int32*) { owns *n; owns d[0..*n]; }
extern void fill(uint8* u, uint64 n) {
    consumes uninitialized(u[0..n]);
    produces u[0..n];
}
extern void spoil(uint8* u, uint64 n) {
    consumes u[0..n];
    produces uninitialized(u[0..n]);
}
extern void drop(int32* d) {
    consumes *d;
    produces uninitialized(*d);
}
int32 global_kept(uint8* u, uint64 n) {
    requires 1 <= n and n < 50;
    consumes file::t;
    consumes uninitialized(u[0..n]);
    ensures result == 39;
}
int32 spoiled_again(uint8* u, uint64 n) {
    requires 1 <= n and n < 50;
    consumes file::t;
    consumes uninitialized(u[0..n]);
    ensures result == 39;
}
int32 still_written(int32* a, uint8* u, uint64 n) {
    requires 1 <= n and n < 50;
    consumes *a;
    consumes file::t;
    consumes uninitialized(u[0..n]);
    ensures result == 0;
}
int32 resource_kept(int32* vn, int32* vd, uint8* u, uint64 n) {
    requires 1 <= n and n < 50;
    consumes uninitialized(u[0..n]);
    consumes vec(vn, vd);
    requires *vn == 1;
    ensures result == 0;
} by {
    step();
    with (vec(vn, vd)) { step(); }
    step();
    close();
}
```

```expect
pass
```
