# Two calls consume two credits and establish the exact final value

This isolates the arithmetic for the shared counter. The caller initializes
the unsigned integer to zero and creates two credits. Each call borrows
the control and spends one credit. The proof of `bump` covers both
possible starting values. The caller needs only the returned control and
the remaining credit count to determine the value.

These calls are sequential. The [shared counter](../examples/shared-counter/)
transfers the same control through a spinlock invariant.

```c filename=pair.c
void bump(unsigned *p) { *p = *p + 1u; }

void pair(unsigned *p) {
    *p = 0;
    bump(p);
    bump(p);
}
```

```click
verifying "pair.c";

authorized resource credit(p: uint32*) {}
resource control(p: uint32*) {
    owns *p;
    owns authority(credit(p));
    fact (*p == 0u32 and count(credit(p)) == 2) or
         (*p == 1u32 and count(credit(p)) == 1) or
         (*p == 2u32 and count(credit(p)) == 0);
}

void bump(uint32* p) {
    owns control(p);
    consumes credit(p);
} by {
    unfold(control(p));
    observe(credit(p));
    have 1 <= count(credit(p));
    if *p == 0u32 {
        have count(credit(p)) == 2;
        destroy(credit(p));
        have count(credit(p)) == 1;
        step();
        have *p == 1u32;
        fold(control(p));
        step_until(function.exit);
        close();
    } else {
        have *p == 1u32;
        have count(credit(p)) == 1;
        destroy(credit(p));
        have count(credit(p)) == 0;
        step();
        have *p == 2u32;
        fold(control(p));
        step_until(function.exit);
        close();
    }
}

void pair(uint32* p) {
    owns *p;
    owns authority(credit(p));
    requires count(credit(p)) == 0;
    ensures count(credit(p)) == 0;
    ensures *p == 2u32;
} by {
    step();
    create(2 of credit(p));
    have count(credit(p)) == 2;
    have *p == 0u32;
    fold(control(p));
    step(bump);
    step(bump);
    unfold(control(p));
    have count(credit(p)) == 0;
    have *p == 2u32;
    step_until(function.exit);
    close();
}
```

```expect
pass
```
