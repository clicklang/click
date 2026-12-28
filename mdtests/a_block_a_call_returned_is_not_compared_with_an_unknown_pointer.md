# A block a call returned is not compared with an unknown pointer

`replace` may free `p` and return a new block at the same address.

```c filename=t.c
int *replace(int *p);
int f(int *p, int *q) {
    int *n = replace(p);
    int r = q == n;
    free(n);
    return r;
}
```

```click
verifying "t.c";

extern int32* replace(int32* p) {
    consumes p[0..1];
    consumes allocation(p, 4);
    produces allocation(result, 4);
    produces result[0..1];
    ensures result != 0;
}

int32 f(int32* p, int32* q) {
    consumes p[0..1];
    consumes allocation(p, 4);
}
```

```expect
fail: comparison of a new allocation with a pointer that is not shown to point to a live object
```
