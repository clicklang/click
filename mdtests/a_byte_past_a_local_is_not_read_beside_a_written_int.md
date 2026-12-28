# A byte past a local is not read beside a written int

`q + 8` is a valid pointer, and reading through it is not.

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
    requires i == 8;
    ensures result == 1;
}
```

```expect
fail: may read outside
```
