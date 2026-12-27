# A `break` that copies a struct owes the invariant about a field

The copy writes every field of `*p`, so the claim about `p->b` is not kept.

```c filename=a_break_that_copies_a_struct_owes_the_invariant_about_a_field.c
struct pair {
    int a;
    int b;
};

void f(struct pair *p, struct pair *q, int n) {
    while (n) {
        *p = *q;
        break;
    }
}
```

```click
verifying "a_break_that_copies_a_struct_owes_the_invariant_about_a_field.c";

void f(struct pair* p, struct pair* q, int32 n) {
    owns *p;
    owns *q;
    ensures p->b == old(p->b);
} by {
    loop {
        decreases 1;
        invariant p->b == old(p->b);
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: unclosed goal
```
