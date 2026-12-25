# An object of 2 GiB or more has a positive size

The size of a whole object is unsigned, as a member's is, so
`defined(g + i)` is a range of `i`, not a contradiction.

```c filename=run.c
signed char g[2147483648UL];
int f(int i) { return 0; }
```

```click
verifying "run.c";

int32 f(int32 i) {
    requires defined(g + i);
    requires i == 7;
    ensures 0 == 1;
}
```

```expect
fail: ensures 0 == 1
```
