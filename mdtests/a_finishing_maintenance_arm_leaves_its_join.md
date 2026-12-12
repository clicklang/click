# A finishing arm proves the enclosing iteration

The finishing arm takes its own path to the back edge. Its sibling reaches
the shared continuation and supplies the interface fact.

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
            if flag == 0 ensuring { fact flag != 0; } then {
                finish();
                step();
            } else {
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
