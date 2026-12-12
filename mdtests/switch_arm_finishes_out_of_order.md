# A middle switch arm finishes even though every C case continues

```c filename=switch_return.c
int f(int tag) {
    int value = 2;
    switch (tag) {
    case 0: value = 3; break;
    case 1: value = 7; break;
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
    branch ensuring { fact value >= 2; fact value <= 4; } {
        0 => { step_until(statement(2).entry); }
        1 => { finish(); step_until(statement(2).entry); step(); close(); }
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
