# A byte of a written local is read at a bounded index

`v.y` is written, so the bounds alone place the read on initialized bytes.

```c filename=read.c
struct s { int x; int y; };
int f(int i) {
    struct s v;
    v.x = 1;
    v.y = 2;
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
    requires 4 <= i;
    requires i < 8;
    ensures result == 1;
}
```

```expect
pass
```
