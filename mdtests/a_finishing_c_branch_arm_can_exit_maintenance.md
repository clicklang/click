# A C branch arm can finish the enclosing iteration

The true arm takes its C body and the rest of the iteration privately. The false arm proves the interface at the join.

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
                true => { finish(); step(); step(); }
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
