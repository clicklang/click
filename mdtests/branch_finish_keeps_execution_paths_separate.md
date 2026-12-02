# A source branch can finish the proof separately in each arm

Both C arms reach the same return statement with different values. Each
proof arm steps through that return under its own path facts.

```c filename=branch_finish.c
int pick(int flag) {
    int value;
    if (flag) {
        value = 1;
    } else {
        value = 0;
    }
    return value;
}
```

```click
verifying "branch_finish.c";

int pick(int flag) {
    ensures result == 0 or result == 1;
} by {
    step();
    branch finish {
        true => {
            step();
            step();
            close();
        }
        false => {
            step();
            step();
            close();
        }
    }
}
```

```expect
pass
```
