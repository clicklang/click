# Two live arrays have different addresses

Two pointers to the starts of distinct live objects compare unequal.

```c filename=two_live_arrays_have_different_addresses.c
int live(void) {
    int a[2];
    int b[2];
    if (a == b) return 7;
    return 0;
}
```

```click
verifying "two_live_arrays_have_different_addresses.c";

int32 live() {
    ensures result == 0;
}
```

```expect
pass
```
