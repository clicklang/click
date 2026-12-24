# A mixed-sign comparison in a resource fact does not bound the index below

`x < n` converts `x` to `uint32`, so it holds at `x == -2` with no cast written.

```c filename=resource_fact_mixed_comparis.c
int f(unsigned char *p) {
    p[-2] = 5;
    p[-2] = 7;
    return p[-2];
}
```

```click
resource holds_five(p: uint8*, n: uint32, x: int32) {
    owns p[0u32..n];
    fact x < n;
    fact p[x] == 5;
}

verifying "resource_fact_mixed_comparis.c";

int32 f(uint8* p) {
    owns p[0u32..4294967295u32];
    owns p[-8..0];
    ensures result == 5;
} by {
    step();
    have p[-2] == 5;
    fold(holds_five(p, 4294967295u32, -2));
    step();
    unfold(holds_five(p, 4294967295u32, -2));
    step();
    close();
}
```

```expect
fail: resource `holds_five` fact reads `p[x]` without a covering contained memory resource
```
