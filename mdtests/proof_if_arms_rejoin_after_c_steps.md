# A proof `if` rejoins after both arms run the same C statement

Each arm steps `a = 0;` under its case and proves the `ensuring` fact. Both
end before `a = a + 1;`, so the rest of the function runs once from the
joined state.

```c filename=proof_if_arms_rejoin_after_c_steps.c
int32 bump(int32 x) {
    int32 a;
    a = 0;
    a = a + 1;
    return a;
}
```

```click
verifying "proof_if_arms_rejoin_after_c_steps.c";

int32 bump(int32 x) {
    ensures result == 1;
} by {
    step();
    if x <= 0 ensuring { fact x <= 0 or x > 0; } then {
        step();
        have x <= 0 or x > 0;
    } else {
        step();
        have x <= 0 or x > 0;
    }
    step();
    step();
    close();
}
```

```expect
pass
```
