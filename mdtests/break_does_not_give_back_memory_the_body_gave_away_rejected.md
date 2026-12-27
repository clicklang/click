# A `break` does not give back memory the body gave away

The body gives `*p` away and leaves. The function's own `*p` is not there after
the loop, under either name.

```c filename=break_does_not_give_back_memory_the_body_gave_away_rejected.c
void drop_cell(unsigned char *p);

void f(unsigned char *p, unsigned char *q) {
    while (1) {
        drop_cell(p);
        break;
    }
    *q = 1;
}
```

```click
verifying "break_does_not_give_back_memory_the_body_gave_away_rejected.c";

extern void drop_cell(uint8* p) { consumes *p; }

void f(uint8* p, uint8* q) {
    consumes *p;
    requires p == q;
} by {
    loop {
        owns *p;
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
fail: missing resource fact `owns q[0]`
```
