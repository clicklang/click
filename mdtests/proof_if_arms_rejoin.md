# A proof `if` exports a shared fact without stepping

The `if` splits on the sign of `x` between two C statements. Both arms prove
the `ensuring` fact. The remaining statements run once from the joined state.

```c filename=proof_if_arms_rejoin.c
int32 bump(int32 x) {
    int32 a;
    a = 0;
    a = a + 1;
    return a;
}
```

```click
verifying "proof_if_arms_rejoin.c";

int32 bump(int32 x) {
    ensures result == 1;
    ensures x <= 0 or x > 0;
} by {
    step();
    step();
    if x <= 0 ensuring { fact x <= 0 or x > 0; } then {
        have x <= 0 or x > 0;
    } else {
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
