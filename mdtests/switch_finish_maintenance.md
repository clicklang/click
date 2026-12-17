# A switch arm can finish its enclosing iteration

Only the default arm rejoins. The zero case checks the back edge privately.

```c filename=switch_finish.c
int count_down(int n, int flag) {
    while (n > 0) {
        switch (flag) {
        case 0: n = n; break;
        default: n = n;
        }
        n--;
    }
    return n;
}
```
```click
verifying "switch_finish.c";
int32 count_down(int32 n, int32 flag) {
    requires n >= 0;
    ensures result == 0;
} by {
    loop {
        invariant n >= 0;
        decreases n;
        maintain by {
            branch ensuring { fact flag != 0; } {
                0 => { finish(); step(); step(); step(); }
                default => { step(); }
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
