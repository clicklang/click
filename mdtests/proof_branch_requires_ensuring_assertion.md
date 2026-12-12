# Branch requires every arm to establish its ensuring assertions

```c filename=advance_missing_fact.c
int32 advance_missing_fact(int32 x) {
    int32 y;
    if (x >= 0) {
        y = x;
    } else {
        y = 0;
    }
    return y;
}
```

```click
verifying "advance_missing_fact.c";

int32 advance_missing_fact(int32 x) {
    ensures result == result by {
        step();
        branch ensuring {
            fact y == x;
        } {
            true => {
                step();
            }
            false => {
                step();
            }
        }
        step();
        close();
    }
}
```

```expect
fail: in else arm of C `if` at region(1):
`4:5 (in advance_missing_fact)` tactic 1: `branch ensuring` did not establish fact
```
