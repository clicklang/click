# The steps after a case that starts an arm are checked

The outer arm's first step at the function exit is itself an `if`. The false
`have` after it is refused.

```c filename=the_steps_after_a_case_that_starts_an_arm_are_checked.c
int f(int *p, int *q, int *o, int n) {
    *o = 1;
    return 0;
}
```

```click
verifying "the_steps_after_a_case_that_starts_an_arm_are_checked.c";

resource cell(o: int32*) { owns *o; }

int32 f(int32* p, int32* q, int32* o, int32 n) {
    requires p == q;
    consumes *q;
    consumes *o;
    produces cell(o);
    produces cell(p);
} by {
    if n == 7 {
        step_until(function.exit);
        if o == p { } else { }
        have 1 == 2 by { close(); }
        fold(cell(o));
        fold(cell(p));
    } else {
        step_until(function.exit);
        fold(cell(o));
        fold(cell(p));
    }
}
```

```expect
fail: could not establish `1 == 2`
```
