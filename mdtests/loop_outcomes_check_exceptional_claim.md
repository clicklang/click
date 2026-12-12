# A throw inside maintain owes the exceptional postcondition

```c filename=throw_in_loop.c
int helper(int x) { return x; }
int caller(int n) {
    while (n > 0) {
        helper(n);
        n = n - 1;
    }
    return n;
}
```

```click
verifying "throw_in_loop.c";

int helper(int x) throws int32 {
    exceptional ensures exception == 7;
}

int caller(int n) throws int32 {
    requires n >= 0;
    ensures result == 0;
    exceptional ensures exception == 8;
} by {
    loop {
        invariant n >= 0;
        decreases n;
        maintain by {
            outcomes {
                returned => {}
                threw => { close(); }
            }
            step();
        }
    }
    step();
    close();
}
```

```expect
fail: exception == 8
```
