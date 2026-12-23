# A nested block's local does not answer for the global it hid

The local `g` ends with its block, so the `return` reads the global `g`.

```c filename=block_hides_global.c
int g = 1;
int f(void) {
    {
        int g = 7;
    }
    return g;
}
```

```click
verifying "block_hides_global.c";

int32 f() {
    owns g;
    requires g == 1;
    ensures result == 7;
}
```

```expect
fail: ensures result == 7
```
