# A list function named `remove` at the library's type is refused

Clang knows the C library's `int remove(const char *)` by name and machine
type. In a file that only declares this one, it assumes that a call changes
nothing through the pointer, so at -O1 `f` returns 1 and not 7.

```c filename=a_function_named_remove_at_the_library_type_is_refused.c
struct node { int v; };

int remove(struct node *n) {
    n->v = 7;
    return 0;
}

int f(void) {
    struct node x;
    x.v = 1;
    remove(&x);
    return x.v;
}
```

```click
verifying "a_function_named_remove_at_the_library_type_is_refused.c";

int32 remove(struct node* n) {
    owns *n;
    ensures n->v == 7;
}

int32 f() {
    ensures result == 7;
}
```

```expect
fail: definition of `remove` with external linkage is not supported
```
