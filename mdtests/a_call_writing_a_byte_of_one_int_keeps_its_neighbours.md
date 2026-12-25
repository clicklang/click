# A call that writes a byte of one int keeps its neighbours

A one-byte write inside `p[1]` misses every byte of `p[0]` and `p[2]`, at a
constant offset and at one the facts bound. So does a range that starts at
byte 4 or later.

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

void wr_from(unsigned char *q, int n, int m) { q[n] = 9; }
void from(int *p, int n, int m) {
    p[0] = 5;
    wr_from((unsigned char *)(void *)p, n, m);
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

void wr_from(uint8* q, int32 n, int32 m) {
    requires 0 <= n;
    requires n < m;
    owns q[n..m];
}

void from(int32* p, int32 n, int32 m) {
    requires 4 <= n;
    requires n < m;
    requires m <= 32;
    owns p[0..8];
    ensures p[0] == 5;
}
```

```expect
pass
```
