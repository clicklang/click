# A switch branch requires an arm for each C case

```c filename=branch_missing_case.c
int choose(int tag) {
    switch (tag) {
    case 1:
        return 1;
    }
    return 0;
}
```

```click
verifying "branch_missing_case.c";

int choose(int tag) {
    ensures result >= 0;
} by {
    branch {
        default => { step(); close(); }
    }
}
```

```expect
fail: switch `branch` is missing case `1`
```
