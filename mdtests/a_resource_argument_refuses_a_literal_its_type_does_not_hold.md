# A resource argument refuses a literal its type does not hold

The literal was read as `uint64` and then negated, which made it `size(1)`.

```c filename=t.c
int f(void) { return 0; }
```

```click
verifying "t.c";
abstract resource size(k: uint64);
int32 f() {
    consumes size((1 : uint64));
    produces size(-18446744073709551615);
}
```

```expect
fail: resource `size` argument 0: `-18446744073709551615` is not a value of uint64
```
