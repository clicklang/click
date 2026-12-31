# Two steps that cancel from a returned pointer stay in the array

```c filename=step.c
int g[1000];
int *id(int *p) { return p; }

int f(int n)
{
    int *a = id(g + 500);
    int *p = a + (n + 1);
    int *q = p - (n + 1);
    unsigned char *b = (unsigned char *)(void *)a;
    unsigned char *c = b + (n + 1);
    unsigned char *d = c - (n + 1);
    return 0;
}
```

The second step of each pair is back at element 500. Its bound is on the whole sum, in
which the two amounts cancel, and not on the amount alone.

```click
verifying "step.c";

int32* id(int32* p) { ensures result == p; }

int32 f(int32 n) {
    requires -501 <= n and n <= 499;
    ensures result == 0;
}
```

```expect
pass
```
