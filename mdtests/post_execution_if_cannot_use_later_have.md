# A return join does not export a fact proved by one arm

The outer proof `if` decides the C branch. The inner `if` in its second
arm rejoins at function exit. Its continuation cannot use a proposition
that only the inner true arm established.

```c filename=pick.c
int32 pick(int32 a, int32 b) {
    if (a > b) {
        return a;
    }
    return b;
}
```

```click
verifying "pick.c";

int32 pick(int32 a, int32 b) {
    ensures result >= a;
} by {
    if a > b {
        step_until(function.exit);
        if old(a) >= old(b) {
            have old(a) >= old(b);
            have result == a;
        } else {
            have result == b;
        }
    } else {
        step_until(function.exit);
        if old(a) >= old(b) {
            have old(a) >= old(b);
            have result == a;
        } else {
            have result == b;
        }
        have old(a) >= old(b);
    }
}
```

```expect
fail: could not establish `old(a) >= old(b)`
```
