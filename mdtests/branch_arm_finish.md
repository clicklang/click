# One C branch arm finishes the function proof

The true arm follows the shared C continuation privately and proves the
function's postconditions. The false arm alone owes the branch interface.
After the branch its facts remain available to the continuation.

```c filename=branch_arm_finish.c
int pick(int flag) {
    int value;
    if (flag) {
        value = 1;
    } else {
        value = 0;
    }
    return value;
}
```

```click
verifying "branch_arm_finish.c";

int32 pick(int32 flag) {
    ensures result == 0 or result == 1;
} by {
    step();
    branch ensuring {
        fact value == 0;
    } {
        true => {
            finish();
            step();
            step();
            close();
        }
        false => {
            step();
        }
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
