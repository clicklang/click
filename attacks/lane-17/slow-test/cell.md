# small4

```c filename=small4.c
struct node { unsigned long word; struct node *right; };
void f(struct node *n) {
    while (1) {
        n->right = 0;
        n = 0;
        break;
    }
}
```

```click
verifying "small4.c";

spec enum Anchor {
    At(struct node*, struct node*)
}

resource frame(n: struct node*) {
    field anchor: Anchor;
    match anchor {
        Anchor::At(nn, saved) => {
            fact n == nn;
            fact n->right == saved;
            owns n->right;
        },
    }
}

void f(struct node* n) {
    consumes state: frame(n);
    ensures true;
} by {
    match state.anchor {
        Anchor::At(nn, saved) => {
            loop {
                owns state: frame(n);
                invariant state.anchor == Anchor::At(nn, saved);
                invariant n == old(n);
                decreases 0;
                initialize by { close(); }
                maintain by {
                    unfold(state);
                    step();
                    have n->right == saved by close();
                    step();
                    step();
                }
            }
            step_until(function.exit);
            close();
        },
    }
}
```

```expect
fail: `have` failed for `n->right == saved`
```
