# A returning proof arm leaves its interface

Only the continuing arm of `if` or `cases` checks the written interface.
Its sibling returns early and proves the function's postcondition.

```c filename=logical_arm_return.c
int choose_if(int n) {
    if (n == 0) { return 7; }
    return 5;
}
int choose_cases(int n) {
    if (n == 0) { return 7; }
    return 5;
}
```

```click
verifying "logical_arm_return.c";

int32 choose_if(int32 n) {
    ensures result == 5 or result == 7;
} by {
    if n == 0 ensuring { fact n != 0; } then {
        have n == 0 by close();
        step();
        step();
        close();
    } else {
        have n != 0 by close();
        step();
    }
    have n != 0 by close();
    step();
    step();
    close();
}

int32 choose_cases(int32 n) {
    requires n == 0 or n == 1;
    ensures result == 5 or result == 7;
} by {
    cases ensuring { fact n == 1; } {
        n == 0 => {
            have n == 0 by close();
            step();
            step();
            close();
        },
        n == 1 => { step(); },
    }
    have n == 1 by close();
    step();
    step();
    close();
}
```

```expect
pass
```
