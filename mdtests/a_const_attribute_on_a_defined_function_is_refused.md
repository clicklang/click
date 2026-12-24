# A `const` attribute on a defined function is refused

GCC at `-O0` drops both calls, and `caller` returns 0 rather than 2.

```c filename=promise.c
int count;
__attribute__((const)) int add(int x) { count = count + 1; return x; }
int caller(void) { count = 0; add(1); add(1); return count; }
```

```click
verifying "promise.c";

int32 add(int32 x) {
    owns count;
    requires 0 <= count and count <= 10;
    ensures count == old(count) + 1;
}
int32 caller() { owns count; ensures result == 2; }
```

```expect
fail: function `add` is declared with the GNU attribute `const`
```
