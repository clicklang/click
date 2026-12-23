# A resource fact's signed index must be proved nonnegative

`(x as uint32) < n` holds at `x == -2` when `n` is `4294967295u32`, but `p[-2]`
is below `p[0u32..n]`. A resource that kept a fact about that unowned byte
would restore it after the byte changed.

```c filename=signed_index_below_range.c
int f(unsigned char *p) {
    p[-2] = 5;
    p[-2] = 7;
    return p[-2];
}
```

```click
resource holds_five(p: uint8*, n: uint32, x: int32) {
    owns p[0u32..n];
    fact (x as uint32) < n;
    fact p[x] == 5;
}

verifying "signed_index_below_range.c";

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
