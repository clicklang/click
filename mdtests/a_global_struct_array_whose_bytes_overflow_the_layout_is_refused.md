# A global array of structs whose bytes overflow the layout is refused

The element count of `table` fits 32 bits and its byte size does not, so the
declaration is refused, as it is for an array of scalars.

```c filename=big.c
struct pair {
    long a;
    long b;
};
struct pair table[600000000];
int f(void) { return 1; }
```

```click
verifying "big.c";
int32 f() { ensures result == 1; }
```

```expect
fail: file-scope array dimensions are too large for `table`
```
