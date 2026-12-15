# Successive departures in a rejoining arm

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
            if flag == 0 {
                if n == 1 { finish(); step(); } else {}
                if n == 2 { finish(); step(); } else {}
            } else {
            }
            have flag == flag;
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
