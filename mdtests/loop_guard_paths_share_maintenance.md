# The guard disjunction is available to one maintenance proof

The proof of `not a implies b` can use the joined fact `a or b`.
It cannot cite either operand unconditionally. The empty body isolates
the logical step from termination and arithmetic.

```c filename=loop_guard_paths_share_maintenance.c
void guard_paths(bool a, bool b) {
    while (a || b) {}
}
```

```click
verifying "loop_guard_paths_share_maintenance.c";
void guard_paths(bool a, bool b) diverges {
    ensures true;
} by {
    loop diverges {
        invariant true;
        maintain by {
            have not a implies b by { close(); }
            step();
        }
    }
}
```

```expect
pass
```
