# Explicit `cases` carries a fact every arm proved

The empty interface requests a join before the first C statement. Every arm
establishes `x > 0`, so the fact survives and the implicit tail runs once.

```c filename=cases_arms_rejoin_with_the_facts_every_arm_proved.c
int32 f(int32 x) {
    if (x > 0) {
        return 1;
    }
    return 0;
}
```

```click
verifying "cases_arms_rejoin_with_the_facts_every_arm_proved.c";

int32 f(int32 x) {
    requires x == 1 or x == 2 or x == 3;
    ensures result == 1;
} by {
    cases ensuring {} {
        x == 1 => { have x > 0; }
        x == 2 => { have x > 0; }
        x == 3 => { have x > 0; }
    }
}
```

```expect
pass
```
