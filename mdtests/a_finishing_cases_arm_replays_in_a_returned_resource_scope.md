# A finishing proof arm skips the return-state join

The selected case leaves the join and restores the resource before the
enclosing function's postcondition is checked.

```c filename=return_if_finish.c
int pick_scoped(int *p, int flag) {
    if (flag == 0) { return 7; }
    else { return 5; }
}
```

```click
verifying "return_if_finish.c";

resource slot(p: int32*) {
    field model: int32;
    owns p[0..1];
}

int32 pick_scoped(int32* p, int32 flag) {
    owns r: slot(p);
    ensures result == 5 or result == 7;
} by {
    branch {
        true => {
            step();
            with(r) {
                cases {
                    result == 7 => {
                        finish();
                        have result == 7 by close();
                    },
                    result == 5 => {},
                }
            }
        }
        false => {
            step();
            with(r) {
                have result == 5 by close();
            }
            close();
        }
    }
}
```

```expect
pass
```
