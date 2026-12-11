# A throwing call leaves the loop while the returned arm continues

```c filename=loop_call.c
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
verifying "loop_call.c";

int helper(int x) throws int32 {
    ensures result == x;
    exceptional ensures exception == 7;
}

int caller(int n) throws int32 {
    requires n >= 0;
    ensures result == 0;
    exceptional ensures exception == 7;
} by {
    loop {
        invariant n >= 0;
        decreases n;
        maintain by {
            outcomes ensuring { fact n > 0; } {
                returned => {}
                threw(error) => { finish(); close(); }
            }
            have n > 0;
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
