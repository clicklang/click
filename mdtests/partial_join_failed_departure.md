# A later sibling cannot justify a finished arm

```c filename=partial.c
int by_if(int n, int flag) { return 0; }
```

```click
verifying "partial.c";

int32 by_if(int32 n, int32 flag) {
    ensures result == 0;
} by {
    if flag == 0 {
        if n == 1 { finish(); step(); have n == 2; } else {}
        if n == 2 { finish(); step(); } else {}
    } else {}
    have flag == flag;
    step();
    close();
}

```

```expect
fail: could not establish `n == 2`
```
