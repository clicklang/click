# a later declarator does not inherit a pointer star

`second` is an `int`, so the struct takes 16 bytes. Click does not model mixed
declarator types in one declaration and names the declarator instead of giving
`second` the type of `first`.

```c filename=c_later_declarator_without_a_star_rejected.c
struct node { int *first, second; int count; };

int size(void) {
    return sizeof(struct node);
}
```

```click
verifying "c_later_declarator_without_a_star_rejected.c";

int size() { ensures result == 24; }
```

```expect
fail: a declarator with 0 pointer `*` in a declaration whose type specifier writes 1
```
