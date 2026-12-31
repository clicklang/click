# A step back by the same difference returns to the start

The first step records `0 <= n - i`, which the step back needs: `0 - (n - i)`
keeps its value, so the two steps cancel.

```c filename=step.c
int there_and_back(short *p, int n, int i) {
    unsigned char *b = (unsigned char *)(void *)p;
    unsigned char *end = b + (n - i);
    unsigned char *start = end - (n - i);
    return 0;
}
```

```click
verifying "step.c";
int32 there_and_back(int16* p, int32 n, int32 i) {
    requires 0 <= i;
    requires i <= n;
    requires n <= 8;
    views p[0..n];
    ensures result == 0;
}
```

```expect
pass
```
