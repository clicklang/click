# An address formed after a loop, or of each iteration's own object



```c filename=order.c
static int bump(int *p) { if (p) { *p = 7; } return 0; }
int after(void) {
    int x = 1;
    int i = 0;
    int r = 0;
    while (i < 2) {
        { r = x + bump(0); }
        i++;
    }
    bump(&x);
    return r;
}
int own(void) {
    int i = 0;
    int r = 0;
    while (i < 2) {
        int x = 1;
        { r = x + bump(0); }
        bump(&x);
        i++;
    }
    return r;
}
```

```click
verifying "order.c";
int32 after() { ensures result == 1; }
int32 own() { ensures result == 1; }
```

```expect
pass
```
