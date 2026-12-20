# A join after a loop allocates past the identities of the body join

The two assignments to `x` merge in the loop. The guard-false exit
retains that value when the following proof split rejoins.

```c filename=choose.c
int id(int x, int y) {
    do { if (y) x = 1; else x = 2; } while (0);
    return x;
}
```

```click
verifying "choose.c";
int32 id(int32 x, int32 y) {
    ensures 1 == 1;
} by {
    loop {
        invariant 1 == 1;
        decreases 0;
        maintain by {
            branch { true => { step(); } false => { step(); } }
        }
    }
    if y == 1 {} else {}
    step_until(function.exit);
    close();
}
```

```expect
pass
```
