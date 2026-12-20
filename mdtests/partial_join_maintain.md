# A later private exit leaves the first maintenance arm's frontier live

The outer split and the nested split both finish their second arm. Only
the first path reaches the shared step, with both assumptions still in scope.

```c filename=count.c
int count(int n, int flag) {
    while (n > 0) { n--; }
    return n;
}
```

```click
verifying "count.c";

int32 count(int32 n, int32 flag) {
    requires n >= 0;
    ensures result == 0;
} by {
    loop {
        invariant n >= 0;
        decreases n;
        maintain by {
            if flag == 0 {
                cases {
                    n == 1 => {}
                    n != 1 => { finish(); step(); }
                }
            } else {
                finish();
                step();
            }
            have flag == 0;
            have n == 1;
            step();
        }
    }
    step();
    close();
}
```

```expect
pass
```
