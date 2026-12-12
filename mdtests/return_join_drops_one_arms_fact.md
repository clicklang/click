# A fact from only one return proof arm stays local

The function can return a positive value. Only the first arm can prove the
fact, so the exact application after the join is refused.

```c filename=return_join_drops_one_arms_fact.c
int identity(int x) { return x; }
```

```click
verifying "return_join_drops_one_arms_fact.c";

int identity(int x) {
    ensures result == x;
} by {
    step_until(function.exit);
    if result <= 0 ensuring {} then {
        have true implies result <= 0;
    } else {}
    apply(true implies result <= 0);
    close();
}
```

```expect
fail: source implication is not an available fact
```
