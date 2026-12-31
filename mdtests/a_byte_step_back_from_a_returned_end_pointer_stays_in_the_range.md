# A byte step back from a returned end pointer stays in the range

```c filename=step.c
int *id(int *p) { return p; }

int f(int *a, int n)
{
    int *b = id(a + n);
    unsigned char *q = (unsigned char *)(void *)b - 1;
    return 0;
}
```

The contract gives `b` one place, `a + n`. The range held at `a` reaches it, so one byte
back is inside.

```click
verifying "step.c";

int32* id(int32* p) { ensures result == p; }

int32 f(int32* a, int32 n) {
    requires 1 <= n;
    owns a[0..n];
    ensures result == 0;
}
```

```expect
pass
```
