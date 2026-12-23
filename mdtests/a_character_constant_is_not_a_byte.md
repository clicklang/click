# A character constant is not one byte

C11 6.4.4.4p10 gives it type `int`.

```c filename=order.c
int size(void) { return sizeof('a'); }
```

```click
verifying "order.c";
int32 size() { ensures result == 1; }
```

```expect
fail: left side evaluated to 4, right side evaluated to 1
```
