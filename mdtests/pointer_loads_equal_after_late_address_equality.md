# Pointer reads before an address equality

Two nonvolatile pointer fields are read before the C branch establishes a
three-link chain between their source addresses. A C pointer comparison
states only that the addresses are equal (`a as uint64 == b as uint64`), not that
the pointers are, and equal addresses do not give equal contents
(`equal_addresses_do_not_give_equal_contents.md`). The contract says that `a`
and `d` have equal addresses only when they are one pointer, so the chain gives
`a == d`, and the already-read values have one `close()` proof of equality.

```c filename=late_pointer_load_equality.c
struct node { struct node *next; };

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
verifying "late_pointer_load_equality.c";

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
