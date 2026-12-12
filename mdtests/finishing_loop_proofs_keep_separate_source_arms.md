# Distinct proofs of the same C loop keep their own finishing arms

The false-guard arm proves the function’s claim privately. The break arm
owes the loop interface and reaches the continuing tactics.

```c filename=loop_otherwise_finish.c
int guard_or_break(int flag, int route) {
    while (flag != 0)
        break;
    return flag;
}
```

```click
verifying "loop_otherwise_finish.c";

int32 guard_or_break(int32 flag, int32 route) {
    ensures result == flag;
} by {
    if route == 0 {
        loop ensuring { fact flag != 0; } {
            decreases 0;
            maintain by { step(); }
            otherwise {
                have flag == 0 by close();
                finish();
                step();
                have result == 0 by close();
                have route == 0 by close();
                close();
            }
        }
    } else {
        loop ensuring { fact flag != 0; } {
            decreases 0;
            maintain by { step(); }
            otherwise {
                have flag == 0 by close();
                finish();
                step();
                have result == 0 by close();
                have route != 0 by close();
                close();
            }
        }
    }
    have flag != 0 by close();
    step();
    close();
}
```

```expect
pass
```
