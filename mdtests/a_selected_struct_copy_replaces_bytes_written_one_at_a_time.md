# A selected struct copy replaces bytes written one at a time

The destination's `int` field was written through a character pointer. The copy
replaces all four bytes, so the second byte is the one of `v.x`. The copy used
to keep the destination's old byte 1.

```c filename=copy.c
struct s { int x; int y; };
int f(int c) {
    struct s v; struct s w; struct s d;
    v.x=0x08070605;v.y=1;w.x=2;w.y=2; d.y=1;
    unsigned char *pd = (unsigned char *)(void *)&d;
    pd[0]=1; pd[1]=1; pd[2]=1; pd[3]=1;
    d = c ? v : w;
    return pd[1];
}
```

```click
verifying "copy.c";

int32 f(int32 c) {
    requires c != 0;
    ensures result == 6;
}
```

```expect
pass
```
