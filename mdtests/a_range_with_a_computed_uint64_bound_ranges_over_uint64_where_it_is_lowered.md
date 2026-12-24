# A range with a computed `uint64` bound ranges over `uint64` where it is lowered

The bound `n + 1u64` reads the C parameter `n`, so the item `k` is a `uint64`
both in the resource's declaration and where the function's proof uses it. The
element past `INT_MAX` is in the range.

```c filename=ones.c
int last(int *p, unsigned long n) { return p[n]; }
int zero(int *p, unsigned long n) { return 0; }
```

```click
verifying "ones.c";
resource ones(p: int32*, n: uint64) {
    owns p[0u64..n + 1u64];
    fact (0..n + 1u64).all(|k| { p[k] == 1 });
}

int32 last(int32* p, uint64 n) {
    views p[0u64..n + 1u64];
    requires n == 3000000000u64;
    requires (0..n + 1u64).all(|k| { p[k] == 1 });
    ensures result == 1;
}

int32 zero(int32* p, uint64 n) {
    owns ones(p, n);
    ensures result == 0;
}
```

```expect
pass
```
