# Bare arms share the proof after the last loop statement

```c filename=count_down.c
int count_down(int n, int flag) {
    while (n > 0) {
        n--;
    }
    return n;
}
```

```click
verifying "count_down.c";
int32 count_down(int32 n, int32 flag) {
    requires n >= 0;
    ensures result == 0;
} by {
    loop {
        invariant n >= 0;
        decreases n;
        maintain by {
            if flag == 0 { step(); } else { step(); }
            have n >= 0;
        }
    }
    step();
    close();
}
```

```expect
pass
```
