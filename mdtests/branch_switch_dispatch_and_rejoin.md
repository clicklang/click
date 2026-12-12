# A switch branch enters the written labels and rejoins after fallthrough

```c filename=branch_switch.c
int score(int tag) {
    int score = 0;
    switch (tag) {
    case 0:
        score = 1;
    case 1:
        score += 2;
        break;
    default:
        score = 4;
    }
    return score;
}
```

```click
verifying "branch_switch.c";

int score(int tag) {
    ensures result >= 2;
} by {
    step_until(statement(1).entry);
    branch ensuring { fact score >= 2; } {
        default => {
            step_until(statement(2).entry);
            have score == 4 by close();
        }
        1 => {
            step_until(statement(2).entry);
            have score == 2 by close();
        }
        0 => {
            step_until(statement(2).entry);
            have score == 3 by close();
        }
    }
    step();
    close();
}
```

```expect
pass
```
