# A contradictory function proof can close before its first C step

```c filename=demo.c
int demo(int n) {
    if (n != 0) {
        return 1;
    }
    return 0;
}
```

```click
verifying "demo.c";
predicate is_zero(n: int32) { n == 0 }
int demo(int n) {
    requires is_zero(n);
    requires n != 0;
    ensures result == 0;
} by {
    reveal(is_zero(n));
    have n != 0 by close();
    close();
}
```

```expect
pass
```
