# A resource fact's index and range may differ in signedness

The index is inside the range once the signed one of the two is known to be
nonnegative.

```c filename=mixed_sign_index.c
int f(int *p) {
    p[2] = 5;
    return p[2];
}
```

```click
resource signed_end(p: int32*, n: int32, x: uint32) {
    owns p[0..n];
    fact 0 <= n and x < (n as uint32);
    fact p[x] == 5;
}

resource signed_index(p: int32*, n: uint32, x: int32) {
    owns p[0u32..n];
    fact 0 <= x and (x as uint32) < n;
    fact p[x] == 5;
}

verifying "mixed_sign_index.c";

int32 f(int32* p) {
    owns p[0..4];
    ensures result == 5;
} by {
    step();
    have p[2] == 5;
    fold(signed_end(p, 4, 2u32));
    unfold(signed_end(p, 4, 2u32));
    fold(signed_index(p, 4u32, 2));
    unfold(signed_index(p, 4u32, 2));
    step();
    close();
}
```

```expect
pass
```
