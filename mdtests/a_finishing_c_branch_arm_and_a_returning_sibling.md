# Both C branch returns prove their postconditions

The true arm uses an explicit `finish()` and the false arm leaves the join by
returning. Each arm proves the postcondition independently.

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
            have result == 1;
            close();
        }
    }
}
```

```expect
pass
```
