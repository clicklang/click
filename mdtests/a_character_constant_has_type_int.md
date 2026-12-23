# A character constant has type `int`

C11 6.4.4.4p10. `sizeof` and `typeof` observe the type.

```c filename=order.c
int size(void) { return sizeof('a'); }
int wide(void) { __typeof__('a') x = 300; return x; }
```

```click
verifying "order.c";
int32 size() { ensures result == 4; }
int32 wide() { ensures result == 300; }
```

```expect
pass
```
