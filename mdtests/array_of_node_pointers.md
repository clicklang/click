# Distinguish child links from embedded nodes

Both arrays hold two pointers to nodes. The field stays an array in its
owner, while the array parameter adjusts to a pointer to the first slot.

```c filename=links.c
struct node {
    int key;
    struct node *child[2];
};

int right_key(struct node *root) {
    return root->child[1]->key;
}

int second_key(struct node *children[2]) {
    return children[1]->key;
}
```

```click
verifying "links.c";

int32 right_key(struct node* root) {
    owns root->child;
    owns root->child[1]->key;
    ensures result == root->child[1]->key;
}

int32 second_key(struct node* children[2]) {
    owns children[0..2];
    owns children[1]->key;
    ensures result == children[1]->key;
}
```

```expect
pass
```
