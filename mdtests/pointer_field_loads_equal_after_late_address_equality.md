# Field reads before an address equality

The reads of `pointer_loads_equal_after_late_address_equality.md`, at a field
eight bytes into each node. The contract line turns the chain of C address
equalities into `a == d`, so `a->next` and `d->next` are one pointer too, and
the reads of one state at them are equal.

```c filename=late_pointer_field_load_equality.c
struct node { int32 tag; struct node *next; };

int32 equal_reads(struct node *a, struct node *b, struct node *c,
                  struct node *d) {
    struct node *x = a->next;
    struct node *y = d->next;
    if (a != b) return 1;
    if (c != d) return 1;
    if (b != c) return 1;
    return x == y;
}
```

```click
verifying "late_pointer_field_load_equality.c";

int32 equal_reads(struct node* a, struct node* b, struct node* c,
                  struct node* d) {
    views a->next;
    views d->next;
    requires a == d or address(a) != address(d);
    requires a == b or address(a) != address(b);
    requires c == d or address(c) != address(d);
    requires b == c or address(b) != address(c);
    ensures result == 1;
} by {
    step();
    step();
    step();
    step();
    branch {
        true => {
            step();
            close();
        }
        false => {}
    }
    branch { true => { step(); close(); } false => {} }
    branch { true => { step(); close(); } false => {} }
    have x == y;
    step();
    close();
}
```

```expect
pass
```
