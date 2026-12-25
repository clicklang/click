# A list is unfolded beside unwritten bytes

```c filename=t.c
struct node {
    int value;
    struct node *next;
};
int f(int *p, struct node *n) {
    if (n) {
        return n->value;
    }
    return 0;
}
```

```click
resource nodes(node: struct node*) {
    if node != 0 {
        owns *node;
        owns nodes(node->next);
    }
}

verifying "t.c";

int32 f(int32* p, struct node* n) {
    owns uninitialized(p[0..4]);
    owns nodes(n);
    ensures result == result;
} by {
    if n == 0 {
        step_until(function.exit);
        close();
    } else {
        unfold(nodes(n));
        step_until(function.exit);
        fold(nodes(n));
        close();
    }
}
```

```expect
pass
```
