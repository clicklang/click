# A struct assignment at an int offset is refused

The two objects lie an unknown number of ints apart, so they may overlap in
part.

```c filename=overlap.c
struct three { int a; int b; int c; };
void f(struct three *p, int i) {
    int *m = (int *)(void *)p;
    struct three *q = (struct three *)(void *)(m + i);
    *q = *p;
}
```

```click
verifying "overlap.c";
void f(struct three* p, int32 i) {
    requires 0 <= i and i < 6;
    owns p[0..4];
}
```

```expect
fail: struct assignment between partially overlapping objects
```
