# A single step cannot fork a conditional return

The conditional can return either value. A written `step()` must stop at
the fork and ask the author to split on `x < 0`. The script ends at the
step so a later tactic cannot be the one that reports the fork.

```c filename=conditional.c
int choose(int x) { return x < 0 ? -1 : 1; }
```

```click
verifying "conditional.c";

int choose(int x) {
    ensures result == -1 or result == 1;
} by {
    step();
}
```

```expect
fail: `step()` would produce multiple execution outcomes
```
