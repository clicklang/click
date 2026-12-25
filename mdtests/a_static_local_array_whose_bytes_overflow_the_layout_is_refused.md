# A static local array whose bytes overflow the layout is refused

The element count of `table` fits 32 bits and its byte size does not, so the
declaration is refused, as it is for a file-scope or automatic array.

```c filename=big.c
int f(void) {
    static long table[600000000];
    return 1;
}
```

```click
verifying "big.c";
int32 f() { ensures result == 1; }
```

```expect
fail: static array size overflows
```
