# Successive calls share the enclosing branch continuation after throws depart

```c filename=branch_outcomes.c
int helper(int x) { return x; }
int caller(int x, int flag) {
    if (flag) {
        int y = helper(x);
        helper(y);
        y = 2;
    }
    return 0;
}
```

```click
verifying "branch_outcomes.c";
int32 helper(int32 x) throws int32 {
    ensures result == x;
    exceptional ensures exception == 7;
}
int32 caller(int32 x, int32 flag) throws int32 {
    ensures result == 0;
    exceptional ensures exception == 7;
} by {
    branch {
        true => {
            step();
            outcomes {
                returned => { step(); }
                threw => { close(); }
            }
            have y == x;
            outcomes { returned => {} threw => { close(); } }
            step();
        }
        false => {}
    }
    step();
    close();
}
```

```expect
pass
```
