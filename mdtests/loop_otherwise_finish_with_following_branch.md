# A finishing guard is retained once across a later branch

```c filename=loop_otherwise_finish.c
int guard_or_break(int flag, int other) {
    while (flag != 0)
        break;
    if (other != 0) { return 1; }
    else { return 2; }
}
```

```click
verifying "loop_otherwise_finish.c";

int32 guard_or_break(int32 flag, int32 other) {
    ensures result == 1 or result == 2;
} by {
    loop ensuring { fact flag != 0; } {
        decreases 0;
        maintain by { step(); }
        otherwise {
            finish();
            branch {
                true => { step(); close(); }
                false => { step(); close(); }
            }
        }
    }
    have flag != 0 by close();
    branch {
        true => { step(); close(); }
        false => { step(); close(); }
    }
}
```

```expect
pass
```
