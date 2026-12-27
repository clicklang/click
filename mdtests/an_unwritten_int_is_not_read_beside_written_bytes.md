# An unwritten int is not read beside written bytes

The narrower stores fill `v[0]` only.

```c filename=read.c
struct s { int x; int y; };
struct s *same(struct s *p) { return p; }
int f(int i) {
    unsigned int v[2];
    ((unsigned char *)(void *)v)[0] = 1;
    ((unsigned char *)(void *)v)[1] = 1;
    ((unsigned char *)(void *)v)[2] = 1;
    ((unsigned char *)(void *)v)[3] = 1;
    unsigned int *q = v;
    unsigned int r = q[i];
    int k = 0;
    if (r < 128u) { k = k + 1; }
    if (r >= 128u) { k = k + 1; }
    return k;
}
```

```click
verifying "read.c";

struct s* same(struct s* p) {
    ensures result == p;
}
int32 f(int32 i) {
    requires i == 1;
    ensures result == 1;
}
```

```expect
fail: read of uninitialized storage
```
