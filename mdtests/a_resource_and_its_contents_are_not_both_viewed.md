# A contract cannot view a resource and also its contents

`views list(a)` already lets the function read `*a`. A second clause that
views `*a` is unsupported, and the refusal says so. This used to be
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

verifying "head.c";

struct node* second(struct node* a) {
    requires a != 0;
    views list(a);
    views *a;
}
```

```expect
fail: more than one `views` clause of the contract covers `views *a`. Keep only one of them.
```
