# A finishing false-guard exit skips the ordinary loop join

The false-guard arm proves the function’s claim privately. The break arm
owes the loop interface and reaches the continuing tactics.

```c filename=loop_otherwise_finish.c
int guard_or_break(int flag) {
    while (flag != 0)
        break;
    return flag;
}
```

```click
verifying "loop_otherwise_finish.c";

int32 guard_or_break(int32 flag) {
    ensures result == flag;
} by {
    loop ensuring { fact flag != 0; } {
        decreases 0;
        maintain by { step(); }
        otherwise {
            have flag == 0 by close();
            finish();
            step();
            have result == 0 by close();
            close();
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
