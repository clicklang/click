# A call that writes some byte of an int forgets the int

The facts place the written byte after the address of `*p`, not after its last
byte.

```c filename=some_byte_of_int.c
void wr(unsigned char *q) { *q = 9; }
int f(int *p, int i) {
    wr(((unsigned char *)(void *)p) + i);
    return 0;
}
```

```click
verifying "some_byte_of_int.c";

void wr(uint8* q) { owns *q; }

int32 f(int32* p, int32 i) {
    requires 1 <= i;
    requires i < 4;
    owns *p;
    ensures *p == old(*p);
}
```

```expect
fail: `ensures *p == old(*p)` failed
```
