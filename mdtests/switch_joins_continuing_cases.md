# A switch with a returning case

```c filename=switch_return.c
int f(int tag) {
    int value = 2;
    switch (tag) {
    case 0: value = 3; break;
    case 1: return 7;
    default: value = 4;
    }
    return value;
}
```

```click
verifying "switch_return.c";
int f(int tag) {
    ensures result >= 2;
} by {
    step_until(statement(1).entry);
    branch ensuring { fact value >= 2; } {
        0 => { step_until(statement(2).entry); }
        1 => { step(); close(); }
        default => { step_until(statement(2).entry); }
    }
    have value >= 2 by close();
    step();
    close();
}
```

```expect
pass
```
