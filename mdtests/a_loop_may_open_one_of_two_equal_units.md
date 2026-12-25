# A loop may open one of two equal units

Each pass opens one unit and closes it beside the other.

```c filename=a_loop_may_open_one_of_two_equal_units.c
void lend(void);
void g(int n) {
    while (n > 0) {
        lend();
        n = n - 1;
    }
}
```

```click
verifying "a_loop_may_open_one_of_two_equal_units.c";
abstract resource t(k: int32);
resource w(k: int32) { owns t(k); }
extern void lend() { owns t(0); }
void g(int32 n) {
    requires n >= 0;
    owns 2 of w(0);
} by {
    loop {
        decreases n;
        invariant n >= 0;
        maintain by {
            unfold(w(0));
            step();
            fold(w(0));
            step();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
