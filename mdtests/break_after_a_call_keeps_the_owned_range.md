# A `break` after a call keeps the owned range

The call takes `*p` out of `p[0..n]` and gives it back in pieces. The loop
declares everything the function owns, so nothing is withheld from its body.

```c filename=break_after_a_call_keeps_the_owned_range.c
void g(unsigned char *p);

void f(unsigned char *p, int n) {
    while (1) {
        g(p);
        break;
    }
}
```

```click
verifying "break_after_a_call_keeps_the_owned_range.c";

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
