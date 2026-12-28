# A cell a call may write through an alias is not kept

`end` names the cell `o[i]`, and nothing says that it is not `b[0]`. The call also
ends a block, which says nothing about what it wrote.

```c filename=t.c
void end(int *o, int i, int *p);
int f(int *a, int i, int *b, int *p) {
    int before = b[0];
    end(a, i, p);
    return b[0] == before;
}
```

```click
verifying "t.c";

resource block(p: int32*) {
    owns p[0..4];
    owns allocation(p, 16);
    fact p != 0;
}

extern void end(int32* o, int32 i, int32* p) {
    requires 0 <= i and i < 4;
    owns o[0..4];
    consumes block(p);
}

int32 f(int32* a, int32 i, int32* b, int32* p) {
    requires 0 <= i and i < 4;
    owns a[0..4];
    requires b == a + i;
    consumes block(p);
    ensures result == 1;
}
```

```expect
fail: `ensures result == 1` failed
```
