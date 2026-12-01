# Bare `cases` refuses a written continuation

The arms both stop before the first C statement. A proof with a shared
continuation must request a join with `ensuring`.

```c filename=cases_arms_that_do_not_rejoin_are_refused.c
int32 f(int32 x) {
    if (x > 0) {
        return 1;
    }
    return 0;
}
```

```click
verifying "cases_arms_that_do_not_rejoin_are_refused.c";

int32 f(int32 x) {
    requires x == 1 or x == 2;
    ensures result == 1;
} by {
    cases {
        x == 1 => { }
        x == 2 => { }
    }
    step();
}
```

```expect
fail: a proof `cases` without `ensuring` finishes its proof in each arm
```
