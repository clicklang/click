# Nested logical arms can finish a C branch in maintenance

Both logical arms finish the iteration privately, one before the assignment
and one at the end of the C branch. Only the false C arm owes the interface.

```c filename=finish_iteration.c
int count_down(int n, int flag) {
    while (n > 0) {
        if (flag == 0) { n = n; }
        else { n = n; }
        n--;
    }
    return n;
}
```
```click
verifying "finish_iteration.c";
int32 count_down(int32 n, int32 flag) {
    requires n >= 0;
    ensures result == 0;
} by {
    loop {
        invariant n >= 0;
        decreases n;
        maintain by {
            branch ensuring { fact flag != 0; } {
                true => {
                    if n == 1 {
                        finish();
                        step();
                        step();
                    } else {
                        step();
                        finish();
                        step();
                    }
                }
                false => { step(); }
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
