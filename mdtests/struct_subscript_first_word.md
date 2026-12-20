# A struct subscript cannot stand in for its first field

The result is an integer. The subscript selects a complete `struct node`,
even though its first field has the right scalar type.

```c filename=struct_word.c
struct node { int value; struct node *left; struct node *right; };
int child_value(struct node *node) { return node->left->value; }
```

```click
verifying "struct_word.c";

int32 child_value(struct node* node) {
    views node->left;
    requires node->left != 0;
    views node->left->value;
    ensures result == node->left[0];
}
```

```expect
fail: a subscript of `struct node` yields a struct
```
