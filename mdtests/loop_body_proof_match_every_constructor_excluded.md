# An exhaustive match can refute a loop iteration

At the loop body the invariants rule out both constructors. There is no
back edge or live arm that owes the join interface.

```c filename=read.c
int read(int* p, int n) {
    int i = 0;
    while (i < n) {
        *p = 42;
        i = i + 1;
    }
    return 42;
}
```

```click
verifying "read.c";
spec enum Side { Left, Right }
resource cell() { field side: Side; }
int read(int* p, int n) {
    requires n >= 0;
    owns c: cell();
    requires n > 0 implies c.side != Side::Left;
    requires n > 0 implies c.side != Side::Right;
    ensures result == 42;
} by {
    step();
    step();
    loop {
        decreases n - i;
        owns c: cell();
        invariant i >= 0;
        invariant i <= n;
        invariant n > 0 implies c.side != Side::Left;
        invariant n > 0 implies c.side != Side::Right;
        initialize by close();
        maintain by {
            have n > 0;
            have c.side != Side::Left;
            have c.side != Side::Right;
            match c.side ensuring { fact false; } {
                Side::Left => { close(); },
                Side::Right => { close(); },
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
