# A list function named `remove` at another type verifies

Compilers take a function for the C library's `remove` only at that function's
machine type. One with a second parameter is the program's own.

```c filename=a_function_named_remove_at_another_type_verifies.c
struct node { int v; };

int remove(struct node *n, int v) {
    n->v = v;
    return 0;
}

int f(void) {
    struct node x;
    x.v = 1;
    remove(&x, 7);
    return x.v;
}
```

```click
verifying "a_function_named_remove_at_another_type_verifies.c";

int32 remove(struct node* n, int32 v) {
    owns *n;
    ensures n->v == v;
}

int32 f() {
    ensures result == 7;
}
```

```expect
pass
```
