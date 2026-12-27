# A call that writes a byte inside an int forgets the int

`wr` writes byte 3 of `*p`. The byte lies after the address of the int and still
in the int, so `*p` is no longer 5.

```c filename=byte_in_int.c
void wr(unsigned char *q) { *q = 9; }
int f(int *p) {
    *p = 5;
    wr(((unsigned char *)(void *)p) + 3);
    return 0;
}
```

```click
verifying "byte_in_int.c";

void wr(uint8* q) { owns *q; }

int32 f(int32* p) {
    owns *p;
    ensures *p == 5;
}
```

```expect
fail: `ensures *p == 5` failed
```
