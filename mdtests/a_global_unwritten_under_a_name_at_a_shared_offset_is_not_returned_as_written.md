# A global unwritten under a name at a shared offset is not returned as written

`e + i == g + i` makes `e` and the global one array. The owner of `g[0..4]`
supplies `e[0..4]`, so its unwritten bytes are the returned ones.

```c filename=shared_offset.c
unsigned char g[4];

void mess(unsigned char *d);

int f(unsigned char *e, int i) {
    mess(g);
    return 0;
}

int top(void) {
    f(g, 0);
    return g[0];
}
```

```click
verifying "shared_offset.c";

extern void mess(uint8* d) {
    consumes d[0..4];
    produces uninitialized(d[0..4]);
}

int32 f(uint8* e, int32 i) {
    requires e + i == g + i;
    requires 0 <= i;
    requires i <= 1;
    consumes g[0..4];
    produces e[0..4];
    ensures 0 == 0;
}

int32 top() {
    owns g[0..4];
    ensures 0 == 0;
}
```

```expect
fail: as initialized memory, but has not initialized every byte of it
```
