# Pointers to two ended locals are not compared

A compiler may give both locals one address, so the comparison has no
dependable answer (C11 6.2.4p2).

```c filename=ended_locals_compared.c
int f(void) {
    int *p;
    int *q;
    { int a = 1; p = &a; }
    { int b = 2; q = &b; }
    return p == q;
}
```

```click
verifying "ended_locals_compared.c";

int f() { ensures result == 0; }
```

```expect
fail: use of a pointer to a local whose lifetime has ended
```
