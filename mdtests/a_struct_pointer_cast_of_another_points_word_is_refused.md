# A struct pointer cast of another point's word is refused

A cast of a word read through an entry-state address must be written with
`old(...)` around the whole cast.

```c filename=tagged.c
struct node { unsigned long parent; struct node *left; };
int keep(struct node *n, struct node *p) { return 0; }
```

```click
verifying "tagged.c";

int32 keep(struct node *n, struct node *p) {
    owns *n;
    requires ((n->parent & ~3) as (struct node *)) == p;
    ensures result == 0 by {
        have ((load<uint64>(old(n)) & ~3) as (struct node *)) == p by { close(); }
        step_until(function.exit);
        close();
    }
}
```

```expect
fail: put old(...) around the whole cast for an entry-state value
```
