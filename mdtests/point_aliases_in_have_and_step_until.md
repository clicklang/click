# A point alias names the same program point in a step and a nested proof

```c filename=proof_point.c
int same(int x) { return x; }
```

```click
verifying "proof_point.c";

int same(int x) {
    ensures result == x;
} by {
    let returned = function.exit;
    step_until((returned));
    have at(returned, x) == x by close();
    have x == x by {
        let entry = function.entry;
        have at(entry, x) == x by close();
        close();
    }
    close();
}
```

```expect
pass
```
