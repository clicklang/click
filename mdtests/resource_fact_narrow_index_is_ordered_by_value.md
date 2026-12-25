# A narrow signed index is ordered by its value

`-128 <= x` reads like a lower bound, but the range starts at zero and `x < n`
converts the sign-extended `x`.

```c filename=resource_fact_narrow_index_i.c
int f(unsigned char *p) {
    p[-2] = 5;
    p[-2] = 7;
    return p[-2];
}
```

```click
resource holds_five(p: uint8*, n: uint32, x: int8) {
    owns p[0u32..n];
    fact -128 <= x and x < n;
    fact p[x] == 5;
}

verifying "resource_fact_narrow_index_i.c";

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
