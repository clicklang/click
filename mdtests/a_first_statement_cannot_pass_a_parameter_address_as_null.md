# A parameter's address is not null in the first statement

The callee requires a null pointer when `n` is zero. The first statement
passes a parameter's address with `n` zero, so the call is refused.

```c filename=address.c
void use(int *d, unsigned long n);

int f(int k) {
    use(&k, 0);
    return 1;
}
```

```click
verifying "address.c";

extern void use(int32* d, uint64 n) {
    requires n == 0u64 implies d == 0;
    ensures 0 == 0;
}

int32 f(int32 k) {
    ensures result == 1;
}
```

```expect
fail: unproved obligation: `0 == 0u64 implies &k == 0`
```
