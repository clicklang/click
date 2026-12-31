# A byte step by a sum from the middle of a block past its end is refused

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

With `i - 1` at 5 the step reaches byte 9 of an 8-byte block.

```click
verifying "step.c";

int32* id(int32* p) { ensures result == p; }

int32 f(int32 i) {
    requires -4 <= i - 1 and i - 1 <= 5;
    ensures result == 0;
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
