# A `break` from a branch's last nested `switch` ends the branch's locals

Both switches and the `if` arm end where the inner `break` resumes, so `x`
stops existing there and `p` designates no object.

```c filename=nested_break.c
int f(int n) {
    int r = 0;
    int *p = &r;
    if (n) {
        int x = 7;
        switch (n) {
        case 2:
            r = 2;
            break;
        default:
            switch (n) {
            case 1:
                p = &x;
                break;
            default:
                r = 0;
            }
        }
    }
    return *p;
}
```

```click
verifying "nested_break.c";

int32 f(int32 n) {
    requires n == 1;
    ensures result == 7;
}
```

```expect
fail: invalid memory access
```
