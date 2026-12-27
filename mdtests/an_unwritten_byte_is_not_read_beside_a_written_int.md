# An unwritten byte is not read beside a written int

`q[i]` may lie in the stored `v.x`, so it is not split from that cell. The bytes
outside `v.x` are still unwritten: Clang returns 0 here at `-O1` and `-O2`.

```c filename=read.c
struct s { int x; int y; };
int f(int i) {
    struct s v;
    v.x = 1;
    unsigned char *q = (unsigned char *)(void *)&v;
    int r = q[i];
    int k = 0;
    if (r < 128) { k = k + 1; }
    if (r >= 128) { k = k + 1; }
    return k;
}
```

```click
verifying "read.c";

int32 f(int32 i) {
    requires i == 5;
    ensures result == 1;
}
```

```expect
fail: read of uninitialized storage
```
