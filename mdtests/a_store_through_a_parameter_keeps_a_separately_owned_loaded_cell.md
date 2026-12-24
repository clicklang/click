# a store through a parameter keeps a separately owned loaded cell

The cell behind the loaded pointer has its own owner here, so the store
through `q` cannot reach it and its value is kept.

```c filename=t.c
int g(int **pp, int *q) {
    int *r = *pp;
    *r = 1;
    *q = 2;
    return *r;
}
```

```click
verifying "t.c";

int32 g(int32 **pp, int32 *q) {
    views pp[0..1];
    owns q[0..1];
    owns (*pp)[0..1];
    ensures result == 1;
}
```

```expect
pass
```
