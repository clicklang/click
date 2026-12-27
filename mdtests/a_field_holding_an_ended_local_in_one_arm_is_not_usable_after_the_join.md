# A field holding an ended local in one arm is not usable after the join

`t` ends inside the arm, so on that path the field holds an indeterminate pointer.

```c filename=t.c
struct box { int *p; };
int f(struct box *b, int c) {
    int u;
    if (c) {
        int t = 1;
        b->p = &t;
    } else {
        b->p = 0;
    }
    u = b->p == 0;
    return u;
}
```

```click
verifying "t.c";

int32 f(struct box* b, int32 c) {
    owns b->p;
    ensures true;
} by {
    step();
    branch {
        true => { step(); step(); step(); }
        false => { step(); }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: use of a pointer to a local whose lifetime has ended
```
