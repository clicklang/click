# The address of a 64-bit parameter is not null

A callee that requires a null pointer cannot be passed `&k`, also when the call
is the function's first statement.

```c filename=address.c
void use(long *d, unsigned long n);

int passed(long k, unsigned long n) {
    use(&k, n);
    return 1;
}
```

```click
verifying "address.c";

extern void use(int64* d, uint64 n) {
    requires n == 0u64 implies d == 0;
    ensures 0 == 0;
}

int32 passed(int64 k, uint64 n) {
    ensures result == 1;
}
```

```expect
fail: unproved obligation: `n == 0u64 implies &k == 0`
```
