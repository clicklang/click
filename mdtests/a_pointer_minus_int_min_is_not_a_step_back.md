# A pointer minus INT_MIN is not a step back

The step moves forward by 2147483648 elements. Negating the count in `int32`
gives INT_MIN again, which read the element that far behind `p`.

```c filename=lit.c
int lit(int *p) { return *(p - (-2147483647 - 1)); }
```

```click
verifying "lit.c";
int32 lit(int32* p) {
    owns p[-2147483648..-2147483647];
    ensures result == p[-2147483648];
}
```

```expect
fail: undefined behavior: pointer arithmetic left the pointed-to object
```
