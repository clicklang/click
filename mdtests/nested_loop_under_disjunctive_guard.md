# Loop maintenance under a disjunctive guard

When the outer proof used to run separately for each guard path, the two
proofs of `not a implies b` differed. Expansion copied the inner loop into
both arms and replay looked for a nonexistent third loop.

```c filename=guards.c
void guard_paths(bool a, bool b, bool c) {
    while (a || b) { while (c) {} }
}
```

```click
verifying "guards.c";
void guard_paths(bool a, bool b, bool c) diverges {
    ensures true;
} by {
    loop diverges {
        invariant true;
        maintain by {
            have not a implies b by { close(); }
            loop diverges {
                invariant true;
                maintain by { step(); }
            }
        }
    }
}
```

```expect
pass
```
