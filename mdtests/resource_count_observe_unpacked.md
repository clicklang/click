# Unpacking an owner can reveal a stronger lower bound on a population

One unit may come from a larger batch. After opening the wallet, three
units are available across two owners. Observing them leaves all three
available to return to the caller.

```c filename=witness.c
void inspect(void *p) {}
```

```click
verifying "witness.c";

authorized resource unit(p: void*) {}
resource wallet(p: void*) { owns unit(p); }

void inspect(void* p) {
    owns authority(unit(p));
    owns 2 of unit(p);
    owns wallet(p);
    ensures 3 <= count(unit(p));
} by {
    observe(unit(p));
    have 1 <= count(unit(p));
    unfold(wallet(p));
    observe(3 of unit(p));
    have 3 <= count(unit(p));
    fold(wallet(p));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
