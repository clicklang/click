# A finishing switch arm still owes the decrease

The default case makes progress. The private back edge for zero
leaves the measure unchanged.

```c filename=switch_stall.c
int count_down(int n, int flag) {
    while (n > 0) {
        switch (flag) {
        case 0: n = n; break;
        default: n--;
        }
        n = n;
    }
    return n;
}
```
```click
verifying "switch_stall.c";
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
fail: closure body did not prove every invariant obligation
```
