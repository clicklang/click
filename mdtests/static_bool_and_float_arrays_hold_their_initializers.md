# Static `_Bool` and `float` arrays hold their initializers

Each initializer is converted to the element type, and omitted elements are
zero.

```c filename=static_arrays.c
static const _Bool flags[3] = {5, 0};
static const float scales[2] = {1.5f};

int flag(void) { return flags[0] + flags[1] + flags[2]; }
int scale(void) { return scales[0] == 1.5f && scales[1] == 0.0f; }
```

```click
verifying "static_arrays.c";

int32 flag() { ensures result == 1; }
int32 scale() { ensures result == 1; }
```

```expect
pass
```
