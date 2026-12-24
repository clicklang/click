# A nested block returns from inside

A block whose last statement returns ends its objects with the function, and
the returned value was read while they were live.

```c filename=block.c
int f(int c) {
    if (c) {
        { int x = 5; int *p = &x; return *p; }
    }
    { int y = 5; int *p = &y; return *p; }
}
```

```click
verifying "block.c";

int32 f(int32 c) {
    ensures result == 5;
}
```

```expect
pass
```
