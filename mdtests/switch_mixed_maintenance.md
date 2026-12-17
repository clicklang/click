# Switch arms can finish, return, and rejoin in the same iteration

Case zero finishes the iteration privately. Case two returns from the function.
The other two arms establish the interface and run the shared proof once.

```c filename=switch_mixed.c
int count_down(int n, int flag) {
    while (n > 0) {
        switch (flag) {
        case 0: n = n; break;
        case 1: n = n; break;
        case 2: return 0;
        default: n = n;
        }
        n--;
    }
    return n;
}
```
```click
verifying "switch_mixed.c";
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
                1 => { step(); step(); have flag != 0; }
                2 => { step(); }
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
