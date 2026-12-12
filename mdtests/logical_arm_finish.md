# A finishing logical arm leaves the join

The finishing arm proves the function contract. Only the other arm owes
the interface and runs the shared continuation.
```c filename=logical_arm_finish.c
int pick(int flag) { return 0; }
int pick_cases(int flag) { return 0; }
```
```click
verifying "logical_arm_finish.c";
int32 pick(int32 flag) { ensures result == 0; } by {
    if flag == 0 ensuring { fact flag != 0; } then {
        finish();
        step();
        close();
    } else {
    }
    have flag != 0;
    step();
    close();
}

int32 pick_cases(int32 flag) {
    requires flag == 0 or flag == 1;
    ensures result == 0;
} by {
    cases ensuring { fact flag == 1; } {
        flag == 0 => { finish(); step(); close(); },
        flag == 1 => { },
    }
    have flag == 1;
    step();
    close();
}
```
```expect
pass
```
