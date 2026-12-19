# A loop phase body written inside a proof `match` arm names the arm's bindings

[`loop_clause_reads_arm_bindings.md`](loop_clause_reads_arm_bindings.md) resolves
the proof scope into a loop's *clauses*. Its `initialize` and `maintain`
*bodies* are written in the same scope and must resolve the same names: a
`have` inside a phase body is as much part of the enclosing arm as a `have`
written beside the `loop`.

Both the fixed-state entry proof and the iteration proof inherit the match
arm's bindings. In `spin`, the initializer uses `left_model` in a nested
`have` and the iteration uses it again. In `spin_ranked`, only the iteration
uses it. Each proof uses `reveal` to establish the same equation.

```c filename=loop_phase_body_reads_arm_bindings.c
struct node { int value; struct node *left; };

int spin(struct node *p, int n) {
    int i;
    i = 0;
    while (i < n) {
        i = i + 1;
    }
    return p->value;
}

int spin_ranked(struct node *p, int n) {
    int i;
    i = 0;
    while (i < n) {
        i = i + 1;
    }
    return p->value;
}
```

```click
verifying "loop_phase_body_reads_arm_bindings.c";

spec enum Tree {
    Empty,
    Node(struct node*, int, Tree),
}

resource tree_at(p: struct node*) {
    field model: Tree;
    match model {
        Tree::Empty => { fact p == 0; },
        Tree::Node(id, value, left_model) => {
            owns p->value;
            owns p->left;
            owns left: tree_at(p->left);
            fact p != 0;
            fact p == id;
            fact p->value == value;
            fact left.model == left_model;
        },
    }
}

function head_value(m: Tree) -> int32 {
    match m {
        Tree::Empty => 0,
        Tree::Node(id, value, left_model) => value,
    }
}

int spin(struct node* p, int n) {
    requires n >= 0;
    owns t: tree_at(p);
    requires t.model != Tree::Empty;
    ensures t.model == old(t.model);
} by {
    match t.model {
        Tree::Empty => { close(); },
        Tree::Node(id, value, left_model) => {
            step();
            step();
            loop {
                owns t: tree_at(p);
                decreases n - i;
                invariant i >= 0;
                invariant i <= n;
                invariant t.model == Tree::Node(id, value, left_model);

                initialize by {
                    have i >= 0 by close();
                    have i <= n;
                    have t.model == Tree::Node(id, value, left_model) by {
                        have head_value(Tree::Node(id, value, left_model)) == value by {
                            reveal(head_value(Tree::Node(id, value, left_model)));
                            close();
                        }
                        close();
                    }
                    close();
                }
                maintain by {
                    have head_value(Tree::Node(id, value, left_model)) == value by {
                        reveal(head_value(Tree::Node(id, value, left_model)));
                        close();
                    }
                    have 0 <= to_integer(n - i - 1) by { deduce(i < n, i >= 0, n >= 0); }
                    have to_integer(n - i - 1) < to_integer(n - i) by { deduce(i < n, i >= 0, n >= 0); }
                    step();
                }
            }
            step();
            close();
        },
    }
}

int spin_ranked(struct node* p, int n) {
    requires n >= 0;
    owns t: tree_at(p);
    requires t.model != Tree::Empty;
    ensures n >= 0;
} by {
    match t.model {
        Tree::Empty => { close(); },
        Tree::Node(id, value, left_model) => {
            step();
            step();
            loop {
                owns t: tree_at(p);
                decreases n - i;
                invariant i >= 0;
                invariant i <= n;

                initialize by close();
                maintain by {
                    have head_value(Tree::Node(id, value, left_model)) == value by {
                        reveal(head_value(Tree::Node(id, value, left_model)));
                        close();
                    }
                    step();
                }
            }
            step();
            close();
        },
    }
}
```

```expect
pass
```
