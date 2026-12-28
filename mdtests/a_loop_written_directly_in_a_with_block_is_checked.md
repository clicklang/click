# A loop written directly in a `with` block is checked

`with(two(p)) { ... }` opens `two(p)` for its body and restores it at the end.
A `loop` there is checked on the open resource, as it is outside the block, and
its exit owes the fact `*p == 2` that restoring needs. It was once refused as
an unsupported proof shape. The second function has the block in one arm of an
`if`.

```c filename=fill.c
int fill(int *p) {
    p[0] = 3;
    while (1) {
        p[0] = 2;
        break;
    }
    return 0;
}

int fill_if(int *p, int n) {
    if (n) {
        int i = 0;
        while (i < 5) {
            p[0] = 2;
            i++;
        }
    }
    return 0;
}
```

```click
verifying "fill.c";

resource two(p: int32*) {
    owns *p;
    fact *p == 2;
}

int32 fill(int32* p) {
    owns two(p);
    ensures result == 0;
} by {
    with(two(p)) {
        step();
        loop { decreases 1; }
    }
    step_until(function.exit);
    close();
}

int32 fill_if(int32* p, int32 n) {
    owns two(p);
    ensures result == 0;
} by {
    branch {
        true => {
            step();
            step();
            with(two(p)) {
                loop {
                    decreases 5 - i;
                    invariant 0 <= i and i <= 5;
                    invariant *p == 2;
                }
            }
        }
        false => {}
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
