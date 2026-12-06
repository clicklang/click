# A returned path uses its recorded result fact

`return a < b;` forks inside one expression, so each returned path has its
own `result`. Each arm closes the disjunction from its recorded result fact.

```c filename=exit_transport.c
int32 is_less(uint32 a, uint32 b) {
    return a < b;
}
```

```click
verifying "exit_transport.c";

int32 is_less(uint32 a, uint32 b) {
    ensures result == 0 or result == 1;
} by {
    if a < b {
        step_until(function.exit);
        close();
    } else {
        step_until(function.exit);
        close();
    }
}
```

```expect
pass
```
