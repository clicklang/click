# A selected struct copy leaves no old destination byte

The false counterpart of
`a_selected_struct_copy_replaces_bytes_written_one_at_a_time.md`.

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
    ensures result == 1;
}
```

```expect
fail: left side evaluated to 6, right side evaluated to 1
```
