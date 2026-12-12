# Explicit `cases` rejoins inside a loop body

Each arm of `cases ensuring` proves the same bound. The `maintain` proof
continues once using it.

```c filename=cases_in_a_loop_body_rejoins.c
int32 count_once(int32 flag) {
    int32 i;
    i = 0;
    while (i < 1) { i = i + 1; }
    return i;
}
```

```click
verifying "cases_in_a_loop_body_rejoins.c";

int32 count_once(int32 flag) {
    ensures result == 1;
} by {
    step();
    step();
    loop {
        decreases 1 - i;
        invariant i >= 0;
        invariant i <= 1;
        initialize by close();
        maintain by {
            step();
            have i == 0 or i == 1;
            cases ensuring { fact i >= 0; fact i <= 1; } {
                i == 0 => { have i >= 0; have i <= 1; }
                i == 1 => { have i >= 0; have i <= 1; }
            }
            have i <= 1 by close();
        }
    }
    step();
    close();
}
```

```expect
pass
```
