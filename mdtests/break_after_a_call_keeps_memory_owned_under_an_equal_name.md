# A `break` after a call keeps memory owned under an equal name

The body lends `q[1]` out of `p[0..4]`. After the loop, `*q` is still the `*p`
the function owns, and the pieces join again at the end.

```c filename=break_after_a_call_keeps_memory_owned_under_an_equal_name.c
void g(unsigned char *p);

void f(unsigned char *p, unsigned char *q) {
    while (1) {
        g(q + 1);
        break;
    }
    *q = 1;
}
```

```click
verifying "break_after_a_call_keeps_memory_owned_under_an_equal_name.c";

extern void g(uint8* p) { owns *p; }

void f(uint8* p, uint8* q) {
    owns p[0..4];
    requires p == q;
} by {
    loop {
        owns p[0..4];
        decreases 0;
        initialize by close();
        maintain by { step(); step(); }
    }
    step();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
