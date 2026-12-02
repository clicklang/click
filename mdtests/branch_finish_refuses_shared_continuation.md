# A finishing source branch has no shared continuation

```c filename=branch_finish_continuation.c
int f(int flag) {
    if (flag) {
        return 1;
    } else {
        return 0;
    }
}
```

```click
verifying "branch_finish_continuation.c";

int f(int flag) {
    ensures result == 0 or result == 1;
} by {
    branch finish {
        true => { step(); close(); }
        false => { step(); close(); }
    }
    close();
}
```

```expect
fail: `branch finish` has no shared continuation
```
