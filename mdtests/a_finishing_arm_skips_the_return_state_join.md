# A finishing proof arm skips the return-state join

The branch that finishes checks the function's postcondition privately.
The continuing branch alone checks the interface and executes the suffix.

```c filename=return_if_finish.c
int pick(int flag) {
    return 5;
}
int pick_cases(int flag) {
    return 5;
}
int pick_scoped(int *p, int flag) {
    if (flag == 0) { return 7; }
    else { return 5; }
}
```

```click
verifying "return_if_finish.c";

int32 pick(int32 flag) {
    ensures result == 5;
} by {
    step();
    if flag == 0 ensuring { fact flag != 0; } then {
        finish();
        have result == 5 by close();
    } else {}
    have flag != 0 by close();
    close();
}

int32 pick_cases(int32 flag) {
    requires flag == 0 or flag == 1;
    ensures result == 5;
} by {
    step();
    cases ensuring { fact flag == 1; } {
        flag == 0 => {
            finish();
            have result == 5 by close();
        },
        flag == 1 => {},
    }
    have flag == 1 by close();
    close();
}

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
                if result == 7 ensuring {} then {
                    finish();
                    have result == 7 by close();
                } else {}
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
