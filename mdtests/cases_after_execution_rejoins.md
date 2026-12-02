# Bare `cases` after function exit rejoins

The checked disjunction has one live arm. The continuation retains its state.

```c filename=cases_after_execution_rejoins.c
int32 f(int32 x) {
    return x;
}
```

```click
verifying "cases_after_execution_rejoins.c";

int32 f(int32 x) {
    requires x == 1;
    ensures result >= 1;
} by {
    step_until(function.exit);
    cases {
        x == 1 => { }
        x == 2 => { }
    }
    close();
}
```

```expect
pass
```
