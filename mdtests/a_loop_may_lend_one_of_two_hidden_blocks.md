# A loop may lend one of two hidden blocks

Each pass lends one of two equal units and gets it back beside the other.

```c filename=a_loop_may_lend_one_of_two_hidden_blocks.c
void lend(void);
void g(int n) {
    while (n > 0) {
        lend();
        n = n - 1;
    }
}
```

```click
verifying "a_loop_may_lend_one_of_two_hidden_blocks.c";
resource r(k: int32) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
    owns q[0..1];
}
extern void lend() { owns r(0); }
void g(int32 n) {
    requires n >= 0;
    owns 2 of r(0);
} by {
    loop {
        decreases n;
        invariant n >= 0;
        owns 2 of r(0);
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
