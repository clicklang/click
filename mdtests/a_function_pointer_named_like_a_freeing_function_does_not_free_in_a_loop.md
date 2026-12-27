# A function pointer named like a freeing function does not free in a loop

The parameter `drop` hides the function `drop`, which consumes its argument's block.
The loop calls the parameter, so its passes free nothing and may compare `d`.

```c filename=t.c
void drop(int *p);
int f(void (*drop)(int *)) {
    int i = 0;
    int u = 0;
    int *d = 0;
    int **pp = &d;
    while (i < 3) {
        u = d == 0;
        drop(d);
        i = i + 1;
    }
    return u;
}
```

```click
verifying "t.c";

contract void Look(int32* p) { ensures true; }

extern void drop(int32* p) {
    consumes p[0..1];
    consumes allocation(p, 4);
    requires p != 0;
}

int32 f(void (*drop)(int32*)) {
    requires Look(drop);
    ensures true;
} by {
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    step();
    loop {
        invariant 0 <= i and i <= 3;
        decreases 3 - i;
        initialize by close();
        maintain by {
            step();
            step(Look);
            step();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
