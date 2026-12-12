# Finishing cases leave one returned-state continuation

```c filename=return_cases_with_finishing_arms.c
int pick(int flag) { return 5; }
```

```click
verifying "return_cases_with_finishing_arms.c";

int32 pick(int32 flag) {
    requires flag == 0 or flag == 1 or flag == 2 or flag == 3 or flag == 4;
    ensures result == 5;
} by {
    step();
    cases ensuring { fact flag > 0; } {
        flag == 0 => { finish(); have result == 5 by close(); },
        flag == 1 => {},
        flag == 2 => {},
        flag == 3 => { finish(); have result == 5 by close(); },
        flag == 4 => {},
    }
    have flag > 0 by close();
    close();
}
```

```expect
pass
```
