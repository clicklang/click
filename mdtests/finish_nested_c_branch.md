# Logical arms inherit the C branch's private continuation

Each finishing path executes the assignment and the shared return privately.
Only the false C arm must establish the join interface.

```c filename=nested_finish.c
int pick(int flag, int x) {
    int value;
    if (flag) { value = 1; } else { value = 0; }
    return value;
}
```

```click
verifying "nested_finish.c";

int32 pick(int32 flag, int32 x) {
    ensures result == 0 or result == 1;
} by {
    step();
    branch ensuring { fact value == 0; } {
        true => {
            if x >= 0 {
                if x == 0 {
                    finish();
                    step();
                    step();
                    close();
                } else {
                    step();
                    finish();
                    step();
                    close();
                }
            } else {
                finish();
                step();
                step();
                close();
            }
        }
        false => { step(); }
    }
    have flag == 0;
    have value == 0;
    step();
    close();
}
```

```expect
pass
```
