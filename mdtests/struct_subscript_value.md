# A field of a subscripted struct pointer

The subscript retains the type of the node that `left` points to. The
explicit field selection reads the same integer as the arrow expression.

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
    ensures result == node->left[0].value;
}
```

```expect
pass
```
