# A struct store does not run from one global into the next

`g` and `h` are separate objects even at adjacent addresses, so owning both
does not allow one store across them. Placed so and compiled, this returns 2.

```c filename=a.c
struct q { int a; int b; };
struct q s;
int g;
int h;
int f(void) {
    h = 1;
    *(struct q *)(void *)&g = s;
    return h;
}
```

```click
verifying "a.c";
int32 f() {
    views s;
    owns g;
    owns h;
    requires address(&h) == address(&g) + 4;
    requires s.b == 2;
    ensures result == 1;
}
```

```expect
fail: write to storage outside the owned footprint
```
