# A finished arm may split both before and after its `return`

One arm of a `branch` returns inside a written split and then splits its
outcome again. Its expansion keeps each later split in the written arm it
belongs to, beside arms that return once and arms a contradiction closes.

```c filename=arm.c
int by_if(int n) {
    if (n > 0) { return 1; }
    return 0;
}
int nested(int n) {
    if (n > 0) { return 1; }
    return 0;
}
int by_cases(int n) {
    if (n > 0) { return 1; }
    return 0;
}
int three_cases(int n) { if (n > 0) { return 1; } return 0; }
int by_switch(int n, int m) { if (n > 0) { switch (m) { case 1: return 1; case 2: return 1; default: return 0; } } return 0; }
```

```click
verifying "arm.c";

int32 by_if(int32 n) {
    ensures result == 0 or result == 1;
} by {
    branch {
        true => {
            if n < 3 {
                have n < 4 by { close(); }
                step();
                if n < 2 { finish(); } else { finish(); }
            } else {
                step();
                finish();
            }
        }
        false => {}
    }
    step();
    close();
}

int32 nested(int32 n) {
    ensures result == 0 or result == 1;
} by {
    branch {
        true => {
            if n < 3 {
                step();
                finish();
            } else {
                if n < 9 {
                    step();
                    if n < 5 { have n > 2 by { close(); } finish(); } else { finish(); }
                } else {
                    step();
                    finish();
                }
            }
        }
        false => {}
    }
    step();
    close();
}

int32 by_cases(int32 n) {
    ensures result == 0 or result == 1;
} by {
    branch {
        true => {
            have n < 3 or n > 2 by { if n < 3 { close(); } else { close(); } }
            cases {
                n < 3 => { step(); finish(); }
                n > 2 => {
                    step();
                    if n < 5 { finish(); } else { have n > 4 by { close(); } finish(); }
                }
            }
        }
        false => {}
    }
    step();
    close();
}

int32 three_cases(int32 n) {
    requires n != 3;
    ensures result == 0 or result == 1;
} by {
    branch {
        true => {
            have n < 3 or n == 3 or n > 3 by { if n < 3 { close(); } else { if n == 3 { close(); } else { close(); } } }
            cases {
                n < 3 => { step(); finish(); }
                n == 3 => { close(); }
                n > 3 => { step(); if n < 5 { finish(); } else { have n > 4 by { close(); } finish(); } }
            }
        }
        false => {}
    }
    step();
    close();
}

int32 by_switch(int32 n, int32 m) {
    ensures result == 0 or result == 1;
} by {
    branch {
        true => {
            branch {
                1 => { step(); finish(); }
                2 => { step(); if n < 5 { finish(); } else { finish(); } }
                default => { step(); finish(); }
            }
        }
        false => {}
    }
    step();
    close();
}
```

```expect
pass
```
