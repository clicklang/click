# A word read through an alias keeps its written address; its low bit still decides the branch

```c filename=flip.c
struct node { unsigned long pc; struct node *right; };
int flip(struct node *g, struct node *z) {
    struct node *tmp = g->right;
    if (tmp && !(tmp->pc & 1))
        return 1;
    return 0;
}
```

```click
verifying "flip.c";
function zero() -> int32 { 0 }
int flip(struct node *g, struct node *z) {
    owns g->right;
    requires g->right == z;
    requires z != 0;
    owns z->pc;
    requires (z->pc & 1) == zero();
    ensures result == 1;
} by {
    reveal(zero());
    step_until(function.exit);
}
```

```expect
pass
```
