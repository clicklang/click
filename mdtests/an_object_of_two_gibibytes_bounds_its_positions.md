# Positions in an object of 2 GiB or more

A signed 32-bit index stays in the object when it is not negative, and a
wider one up to the object's size. The program forms such a position.

```c filename=run.c
signed char g[3000000000UL];
int narrow(int i) { signed char *p = g + i; return 0; }
int wide(unsigned long k) { return 0; }
```

```click
verifying "run.c";

int32 narrow(int32 i) {
    requires defined(g + i);
    ensures 0 <= i;
}
int32 wide(uint64 k) {
    requires defined(g + k);
    ensures k <= 3000000000u64;
}
```

```expect
pass
```
