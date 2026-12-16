# A single step saves a comparison in a local

```c filename=comparison.c
int check(int x) {
    int b = x > 3;
    return b;
}
```

```click
verifying "comparison.c";

int32 check(int32 x) {
    ensures (x > 3 implies result == 1) and (x <= 3 implies result == 0);
} by {
    step();
    step();
    step();
    if x > 3 {
        have result == 1;
        finish();
        close();
    } else {
        have result == 0;
        finish();
        close();
    }
}
```

```expect
pass
```
