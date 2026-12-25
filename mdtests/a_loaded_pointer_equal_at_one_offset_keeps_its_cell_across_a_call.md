# A loaded pointer equal at one offset keeps its cell across a call

`o[0]` equals `a` only through `a + i == o[0] + i`. The call may write
`a[0..2]`, which is separate from the cell `o[0]`, so that cell keeps its
value.

```c filename=fill.c
void fill(unsigned char *q);

int f(unsigned char *a, unsigned char **o, unsigned long i) {
    unsigned char *s = o[0];
    fill(o[0]);
    return o[0] == s;
}
```

```click
verifying "fill.c";
extern void fill(uint8* q) { owns q[0..2]; }
int32 f(uint8* a, uint8** o, uint64 i) {
    views o[0..1];
    owns a[0..2];
    requires a + i == o[0] + i;
    ensures result == 1;
}
```

```expect
pass
```
