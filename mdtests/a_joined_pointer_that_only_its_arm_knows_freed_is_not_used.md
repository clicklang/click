# A joined pointer that only its arm knows freed is not used

Where `first` is zero and `second` is not, `x` points to the block that `refill` freed.
Only the promise of `look`, in that arm, says so. What the other arm freed does not lift
the refusal.

```c filename=t.c
struct box { int *p; };

/* Frees b->p and stores a new block there. */
void refill(struct box *b);
void look(struct box *b);

int f(struct box *b, int first, int second) {
    int u = 0;
    int *x = b->p;
    if (first) {
        refill(b);
        x = b->p;
    } else {
        look(b);
        if (second) {
            refill(b);
        }
    }
    u = x == 0;
    return u;
}
```

```click
verifying "t.c";

resource full(b: struct box*) {
    owns b->p;
    owns b->p[0..1];
    owns allocation(b->p, 4);
}

extern void refill(struct box* b) {
    owns full(b);
}

extern void look(struct box* b) {
    owns full(b);
    ensures b->p == old(b->p);
}

int32 f(struct box* b, int32 first, int32 second) {
    owns full(b);
    ensures 0 == 0;
} by {
    step();
    step();
    step();
    step();
    branch {
        true => { step(); step(); }
        false => {
            step();
            branch {
                true => { step(); }
                false => {}
            }
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer into a freed allocation
```
