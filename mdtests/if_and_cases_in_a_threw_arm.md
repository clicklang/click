# Logical splits inside a threw arm

A call's thrown outcome can still have an undecided proof condition.
The terminal splits prove each case in its own arm. A split with a
continuation carries the facts established in both live arms.

```c filename=throw_cases.c
int helper(int x) { return x; }
int by_if(int x) { return helper(x); }
int by_cases(int x) { return helper(x); }
int joined(int x) { return helper(x); }
```

```click
verifying "throw_cases.c";

predicate seven(value: int32) { value == 7 }

int helper(int x) throws int32 {
    ensures result == x;
    exceptional ensures exception == 7;
}

int by_if(int x) throws int32 {
    ensures result == x;
    exceptional ensures exception == 7;
} by {
    outcomes {
        returned => { step(); close(); }
        threw(error) => {
            if x == error {
                have x == 7;
                finish();
                close();
            } else {
                have x != 7;
                finish();
                close();
            }
        }
    }
}

int by_cases(int x) throws int32 {
    ensures result == x;
    exceptional ensures exception == 7;
} by {
    outcomes {
        returned => { step(); close(); }
        threw => {
            cases {
                x < exception => { have x < 7; finish(); close(); },
                x >= exception => { have x >= 7; finish(); close(); },
            }
        }
    }
}

int joined(int x) throws int32 {
    ensures result == x;
    exceptional ensures seven(exception);
} by {
    outcomes {
        returned => { step(); close(); }
        threw(error) => {
            if x < 0 {
                have seven(error) by { reveal(seven(error)); close(); }
            } else {
                have seven(error) by { reveal(seven(error)); close(); }
            }
            cases ensuring { fact seven(exception); } {
                x < 7 => { have seven(exception); },
                x >= 7 => { have seven(exception); },
            }
            close();
        }
    }
}
```

```expect
pass
```
