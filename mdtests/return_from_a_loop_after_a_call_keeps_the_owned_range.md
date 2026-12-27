# A `return` from a loop after a call keeps the owned range

The path leaves the function from inside the loop. It owes `p[0..n]`, which it
holds in the pieces the call left.

```c filename=return_from_a_loop_after_a_call_keeps_the_owned_range.c
void g(unsigned char *p);

void f(unsigned char *p, int n) {
    while (1) {
        g(p);
        return;
    }
}
```

```click
verifying "return_from_a_loop_after_a_call_keeps_the_owned_range.c";

extern void g(uint8* p) { owns *p; }

void f(uint8* p, int32 n) {
    owns p[0..n];
    requires 1 <= n;
} by {
    loop {
        owns p[0..n];
        decreases 0;
        initialize by close();
        maintain by { step(); step(); }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
