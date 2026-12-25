# A resource fact may not form an address through an unowned pointer

`&(*pp)[1]` does not read the element, but it loads `*pp`. The body owns no
cell of `pp`, so `f` could change `*pp` while `link(pp, x)` is folded and leave
the folded fact false: here `g` returns 0.

```c filename=link.c
int g(int **pp, int *x) { return *pp + 1 == x; }
int f(int **pp, int *r, int *x) { *pp = r; return g(pp, x); }
```

```click
resource link(pp: int32**, x: int32*) { fact &(*pp)[1] == x; }
verifying "link.c";
int32 g(int32 **pp, int32 *x) {
    views *pp;
    views (*pp)[0..2];
    owns link(pp, x);
    ensures result == 1;
}
int32 f(int32 **pp, int32 *r, int32 *x) {
    requires &(*pp)[1] == x;
    requires r != *pp;
    owns *pp;
    views (*pp)[0..2] as a;
    views r[0..2] as b;
    ensures result == 1;
} by {
    fold(link(pp, x));
}
```

```expect
fail: fact reads `*pp` without a covering contained memory resource with current read authority
```
