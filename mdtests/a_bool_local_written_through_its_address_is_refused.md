# A `_Bool` local written through its address is refused

`set` leaves 200 in `o`, which is no value of a `_Bool`. A compiled program
then reads `a[200]`.

```c filename=local.c
void set(unsigned char *p) { *p = 200; }

int f(void) {
    _Bool o = 0;
    int a[2];
    a[0] = 5;
    a[1] = 6;
    set((unsigned char *)&o);
    int i = o;
    return a[i];
}
```

```click
verifying "local.c";

void set(uint8* p) {
    owns *p;
    ensures 0 == 0;
}

int32 f() {
    ensures result <= 6;
}
```

```expect
fail: undefined behavior: read of a `_Bool` whose byte may not be 0 or 1
```
