# A contract cannot view two resources with the same contents

`list(a)` and `head(a)` both hold `*a`, so viewing both is unsupported. The
refusal names the shared contents. This used to be
reported as an internal error.

```c filename=head.c
struct node { struct node *next; };

struct node *second(struct node *a) { return a->next; }
```

```click
resource list(p: struct node*) {
    if p != 0 {
        owns *p;
        owns list(p->next);
    }
}

resource head(p: struct node*) {
    owns *p;
}

verifying "head.c";

struct node* second(struct node* a) {
    requires a != 0;
    views list(a);
    views head(a);
}
```

```expect
fail: more than one `views` clause of the contract covers `views *a`. Keep only one of them.
```
