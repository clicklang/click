# A nested loop guard can finish its enclosing iteration

```c filename=finish_outer_iteration.c
int finish_outer_iteration(int n, int flag) {
    while (n > 0) {
        while (flag != 0)
            break;
        n = 0;
    }
    return n;
}
```

```click
verifying "finish_outer_iteration.c";

int32 finish_outer_iteration(int32 n, int32 flag) {
    requires n >= 0;
    ensures result == 0;
} by {
    loop {
        invariant n >= 0;
        decreases n;
        maintain by {
            loop ensuring { fact flag != 0; } {
                decreases 0;
                maintain by { step(); }
                otherwise {
                    have flag == 0 by close();
                    finish();
                    step();
                }
            }
            have flag != 0 by close();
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
