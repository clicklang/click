# The size of a struct of 2 GiB or more is not negative

`sizeof` in a contract is C's `size_t` value.

```c filename=run.c
struct b { int x; int z[600000000]; int w; };
int f(void) { return 0; }
```

```click
verifying "run.c";

int32 f() {
    ensures sizeof(struct b) < 0;
}
```

```expect
fail: 2400000008u64 < 0
```
