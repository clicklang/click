# Returning C branch arms prove their own exits

Both arms return, so neither has to establish the interface. Each arm proves
the function's postcondition.

```c filename=sign.c
int sign(int x) {
    if (x < 0) {
        return -1;
    } else {
        return 1;
    }
}
```

```click
verifying "sign.c";

int sign(int x) {
    ensures result == -1 or result == 1;
} by {
    branch ensuring { fact x == 0; } {
        true => { step_until(function.exit); close(); }
        false => { step_until(function.exit); close(); }
    }
}
```

```expect
pass
```
