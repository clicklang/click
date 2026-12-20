# The resource scope is restored on both private and shared exits.

```c filename=count_down.c
int count_down(int *p, int n, int flag) {
    while (n > 0) {
        n--;
    }
    return n;
}
```
```click
verifying "count_down.c";
resource slot(p: int32*) {
    field model: int32;
    owns p[0..1];
}
int32 count_down(int32* p, int32 n, int32 flag) {
    owns r: slot(p);
    requires n >= 0;
    ensures result == 0;
} by {
    loop {
        invariant n >= 0;
        decreases n;
        maintain by {
            with(r) {
                if flag == 0 {
                    if n == 1 { finish(); step(); } else {}
                    if n == 2 { finish(); step(); } else {}
                } else {}
                have flag == flag;
                step();
            }
        }
    }
    step();
    close();
}
```
```expect
pass
```
