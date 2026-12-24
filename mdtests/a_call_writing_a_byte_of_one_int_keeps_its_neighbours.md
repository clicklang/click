# A call that writes a byte of one int keeps its neighbours

A one-byte write inside `p[1]` misses every byte of `p[0]` and `p[2]`, at a
constant offset and at one the facts bound.

```c filename=byte_beside_int.c
void wr(unsigned char *q) { *q = 9; }
int constant(int *p) {
    p[0] = 5;
    p[2] = 7;
    wr(((unsigned char *)(void *)p) + 7);
    return 0;
}

int symbolic(int *p, int i) {
    p[0] = 5;
    wr(((unsigned char *)(void *)p) + i);
    return 0;
}
```

```click
verifying "byte_beside_int.c";

void wr(uint8* q) { owns *q; }

int32 constant(int32* p) {
    owns p[0..3];
    ensures p[0] == 5;
    ensures p[2] == 7;
}

int32 symbolic(int32* p, int32 i) {
    requires 4 <= i;
    requires i < 8;
    owns p[0..2];
    ensures p[0] == 5;
}
```

```expect
pass
```
