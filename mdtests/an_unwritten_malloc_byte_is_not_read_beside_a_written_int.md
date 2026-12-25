# An unwritten `malloc` byte is not read beside a written int

The same read as in a local: only the first four bytes were written.

```c filename=read.c
struct s { int x; int y; };
int f(int i) {
    struct s *v = malloc(sizeof(struct s));
    if (v == 0) { return 1; }
    v->x = 1;
    unsigned char *q = (unsigned char *)(void *)v;
    int r = q[i];
    free(v);
    int k = 0;
    if (r < 128) { k = k + 1; }
    if (r >= 128) { k = k + 1; }
    return k;
}
```

```click
verifying "read.c";

int32 f(int32 i) {
    requires 4 <= i;
    requires i < 8;
    ensures result == 1;
}
```

```expect
fail: read of uninitialized storage
```
