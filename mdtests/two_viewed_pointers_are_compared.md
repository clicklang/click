# Two viewed pointers are compared

The views say that both pointers are live when `same` compares them.

```c filename=t.c
int same(int *a, int *b) { return a == b; }
```

```click
verifying "t.c";

int32 same(int32* a, int32* b) {
    views a[0..1];
    views b[0..1];
    ensures result == 0 or result == 1;
}
```

```expect
pass
```
