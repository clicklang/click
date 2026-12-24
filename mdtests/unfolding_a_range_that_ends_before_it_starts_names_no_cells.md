# Unfolding a range that ends before it starts names no cells

`p[0..-1]` holds nothing. Its end read as unsigned is 4294967295, and naming that
many cells exhausted memory.

```c filename=unfolding_a_range_that_ends_be.c
void mk(int *p, int n);
int f(int *p) {
    mk(p, -1);
    p[3] = 5;
    p[3] = 7;
    return p[3];
}
```

```click
resource e(p: int32*, n: int32) { owns p[0..n]; }

extern void mk(int32* p, int32 n) { produces p[0..n]; }

verifying "unfolding_a_range_that_ends_be.c";

int32 f(int32* p) {
    owns p[0..4];
    ensures result == 7;
} by {
    step();
    fold(e(p, -1));
    unfold(e(p, -1));
    step();
    step();
    step();
    close();
}
```

```expect
pass
```
