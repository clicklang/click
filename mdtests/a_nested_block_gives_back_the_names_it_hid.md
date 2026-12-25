# A nested block gives back the names it hid

After the block, `g` is the global again and `x` is the outer local, for a
read, a write and a proof point. A GNU statement expression ends its locals the
same way.

```c filename=block_hides_names.c
int g = 1;
int f(void) {
    int x = 2;
    {
        int g = 7;
        int x = 8;
        x = x + g;
    }
    g = g + x;
    int y = ({ int g = 9; g + 1; });
    return g * 100 + y;
}
```

```click
verifying "block_hides_names.c";

int32 f() {
    owns g;
    requires g == 1;
    ensures g == 3;
    ensures at(statement(4).entry, x) == 2;
    ensures result == 310;
}
```

```expect
pass
```
