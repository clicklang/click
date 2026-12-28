# One byte returned unwritten leaves the rest unwritten

`init` writes only `a[0]`. That `take` hands back one byte unwritten says nothing
of the other three, which nothing has written.

```c filename=t.c
void take(unsigned char *a) { }
void init(unsigned char *a) { a[0] = 1; take(a); a[0] = 1; }
int f(void) { unsigned char x[4]; init(x); return x[3]; }
```

```click
verifying "t.c";
void take(uint8* a) {
    consumes a[0..1];
    produces uninitialized(a[0..1]);
}
void init(uint8* a) {
    consumes uninitialized(a[0..4]);
    produces a[0..4];
}
int32 f() {
    ensures result == result;
}
```

```expect
fail: the function produces `a[0..4]` as initialized memory, but has not initialized every byte of it
```
