# One C branch return still owes the shared continuation

Both arms reach function exit. The true arm finishes its own postcondition
proof. The false arm alone owes the join interface and checks the following
tactics.

```c filename=finish_return_branch.c
int sign(int x) {
    if (x < 0) { return -1; } else { return 1; }
}
```

```click
verifying "finish_return_branch.c";

int sign(int x) {
    ensures result == -1 or result == 1;
} by {
    branch ensuring { fact result == 1; } {
        true => {
            step_until(function.exit);
            finish();
            close();
        }
        false => {
            step_until(function.exit);
        }
    }
    have result == 1;
    close();
}
```

```expect
pass
```
