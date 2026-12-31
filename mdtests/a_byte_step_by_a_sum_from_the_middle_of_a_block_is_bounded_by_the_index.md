# A byte step by a sum from the middle of a block is bounded by its index

```c filename=step.c
int g[2];
int *id(int *p) { return p; }

int f(int i)
{
    unsigned char *b = (unsigned char *)(void *)id(g + 1);
    unsigned char *q = b + (i - 1);
    return 0;
}
```

The call returns byte 4 of the 8 bytes of `g`. The step owes `-4 <= i - 1` and `i - 1 <= 4`,
and not that `4 + (i - 1)` fits in an `int32`.

```click
verifying "step.c";

int32* id(int32* p) { ensures result == p; }

int32 f(int32 i) {
    requires -4 <= i - 1 and i - 1 <= 4;
    ensures result == 0;
}
```

```expect
pass
```
