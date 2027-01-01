# A resource field as a resource argument is a type error

A `field` is a value of the model. A resource argument in the body is a C value.

```c filename=a_resource_field_as_a_resource_argument_is_a_type_error.c
struct node { int value; };
int f(struct node *n) { return 1; }
```

```click
verifying "a_resource_field_as_a_resource_argument_is_a_type_error.c";

resource leaf(n: struct node*) {
    owns n->value;
}

resource link(n: struct node*) {
    field next: struct node*;
    owns leaf(next);
}

int32 f(struct node* n) {
    owns l: link(n);
    ensures result == 1;
}
```

```expect
fail: resource fields are symbolic Click values, not C arguments
```
