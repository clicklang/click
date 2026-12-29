# Unwritten bytes are not returned under a name equal at one offset

`a + i == o[0] + i` makes `a` and `o[0]` one pointer, though it names neither,
so `a` is left unwritten by the call.

```c filename=drop.c
void drop(unsigned char *q);

void f(unsigned char *a, unsigned char **o, unsigned long i) {
    drop(o[0]);
}
```

```click
verifying "drop.c";
extern void drop(uint8* q) {
    consumes q[0..2];
    produces uninitialized(q[0..2]);
}
void f(uint8* a, uint8** o, uint64 i) {
    views o[0..1];
    requires a + i == o[0] + i;
    owns a[0..2];
}
```

```expect
fail: has not initialized every byte of it
```
