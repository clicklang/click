# An `exact` masked word is cast to a struct pointer

A tagged parent pointer is a `uint64` word whose low bits are flags. A proof
can name the pointer it holds by masking the word and casting it to the
struct's pointer type. `exact(...)` has no C form, so the cast is Click's own,
as it is for every other pointer type. Storing the word back into its own cell
leaves the plain load naming the earlier read, so the read made after the store
is written with `exact`.

```c filename=tagged.c
struct node { unsigned long parent; struct node *left; };
int keep(struct node *n, struct node *p) {
    n->left = 0;
    n->parent = n->parent;
    return 0;
}
```

```click
verifying "tagged.c";

int32 keep(struct node *n, struct node *p) {
    owns *n;
    requires ((n->parent & ~3) as (struct node *)) == p;
    ensures result == 0 by {
        step();
        step();
        have ((exact(load<uint64>(n)) & ~3) as (struct node *)) == p by { close(); }
        have ((exact(n->parent) & ~3) as (struct node *)) == p by { close(); }
        have ((load<uint64>(n) & ~3) as (struct node *)) == p by { close(); }
        step_until(function.exit);
        close();
    }
}
```

```expect
pass
```
