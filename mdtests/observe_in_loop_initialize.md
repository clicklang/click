# Observe a composite in a loop initialization proof

The initialization proof projects the resource in its fixed program
state. The initialized invariant is the only fact the loop needs from
the helper.

```c filename=observe_in_loop_initialize.c
int run(int *p, unsigned int n) {
    while (n > 0) {
        n--;
    }
    return 0;
}
```

```click
verifying "observe_in_loop_initialize.c";

resource cell(p: int32*) {
    owns p[0..1];
}

int32 run(int32* p, uint32 n) {
    owns cell(p);
    ensures result == 0;
} by {
    loop {
        decreases n;
        invariant 0u32 <= n;
        initialize by {
            have 0u32 <= n by {
                observe(cell(p));
                observe(p[0..1]);
                close();
            }
            close();
        }
    }
}
```

```expect
pass
```
