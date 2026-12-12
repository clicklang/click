# a matched arm's named child is a structural measure child

`decreases t;` names a contract resource binder, so the measure is the
instance `t` holds at entry. `tree_at` carries a model, so its children live
in the `HeapTree::Node` arm rather than in an `if`-guarded body; that arm's
`owns left:` and `owns right:` children are the direct contained children the
recursive call must pass. The arm is selected by a fact of its own that the
other arm denies: `fact p != 0` against `HeapTree::Empty`'s `fact p == 0`.

```c filename=c_decreases_matched_arm_child.c
struct node {
    int32 value;
    struct node* left;
    struct node* right;
};

int32 tree_depth_ok(struct node* root) {
    if (root == 0) {
        return 1;
    }
    if (tree_depth_ok(root->left) == 0) {
        return 0;
    }
    return tree_depth_ok(root->right);
}
```

```click
import click::separation;
verifying "c_decreases_matched_arm_child.c";

spec enum HeapTree {
    Empty,
    Node(struct node*, int32, HeapTree, HeapTree),
}

resource tree_at(p: struct node*) {
    field model: HeapTree;
    match model {
        HeapTree::Empty => { fact p == 0; },
        HeapTree::Node(identity, value, left_model, right_model) => {
            owns p->value;
            owns p->left;
            owns p->right;
            owns left: tree_at(p->left);
            owns right: tree_at(p->right);
            fact p != 0;
            fact p == identity;
            fact p->value == value;
            fact left.model == left_model;
            fact right.model == right_model;
        },
    }
}

int32 tree_depth_ok(struct node* root) {
    owns t: tree_at(root);
    decreases t;
    ensures t.model == old(t.model);
} by {
    match t.model {
        HeapTree::Empty => {
            unfold(t);
            step_until(function.exit);
            let t = fold(tree_at(root), { model: HeapTree::Empty });
            close();
        },
        HeapTree::Node(identity, value, left_model, right_model) => {
            let { left: l, right: r } = unfold(t);
            branch { true => { step(); close(); } false => {} }
            // Preserve the int32 cell itself, excluding struct padding.
            have separate(l, memory((&root->value)[0..1])) by close();
            have separate(l, memory(root->left)) by close();
            have separate(l, memory(root->right)) by close();
            step(tree_depth_ok, { t: l });
            have contains(at(statement(1).entry, l), statement(1).call(tree_depth_ok, 0).footprint) by close();
            apply(separation::contains_refl(memory((&root->value)[0..1])));
            apply(separation::separate_restrict(at(statement(1).entry, l), memory((&root->value)[0..1]), statement(1).call(tree_depth_ok, 0).footprint, memory((&root->value)[0..1])));
            have root->value == at(statement(1).entry, root->value) by {
                preserve(memory((&root->value)[0..1]), statement(1).call(tree_depth_ok, 0));
            }
            apply(separation::contains_refl(memory(root->left)));
            apply(separation::separate_restrict(at(statement(1).entry, l), memory(root->left), statement(1).call(tree_depth_ok, 0).footprint, memory(root->left)));
            have root->left == at(statement(1).entry, root->left) by {
                preserve(memory(root->left), statement(1).call(tree_depth_ok, 0));
            }
            apply(separation::contains_refl(memory(root->right)));
            apply(separation::separate_restrict(at(statement(1).entry, l), memory(root->right), statement(1).call(tree_depth_ok, 0).footprint, memory(root->right)));
            have root->right == at(statement(1).entry, root->right) by {
                preserve(memory(root->right), statement(1).call(tree_depth_ok, 0));
            }
            branch {
                true => {
                    step();
                    let t = fold(tree_at(root), { model: old(t.model), left: l, right: r }) {
                        requires root->value == value by {
                            rewrite(at(function.entry, value), at(function.entry, root->value));
                            close();
                        }
                    }
                    close();
                }
                false => {}
            }
            have separate(r, memory((&root->value)[0..1])) by close();
            have separate(r, memory(root->left)) by close();
            have separate(r, memory(root->right)) by close();
            step(tree_depth_ok, { t: r });
            have contains(at(statement(2).entry, r), statement(2).call(tree_depth_ok, 0).footprint) by close();
            apply(separation::contains_refl(memory(root->left)));
            apply(separation::separate_restrict(at(statement(2).entry, r), memory(root->left), statement(2).call(tree_depth_ok, 0).footprint, memory(root->left)));
            have root->left == at(statement(2).entry, root->left) by {
                preserve(memory(root->left), statement(2).call(tree_depth_ok, 0));
            }
            apply(separation::contains_refl(memory(root->right)));
            apply(separation::separate_restrict(at(statement(2).entry, r), memory(root->right), statement(2).call(tree_depth_ok, 0).footprint, memory(root->right)));
            have root->right == at(statement(2).entry, root->right) by {
                preserve(memory(root->right), statement(2).call(tree_depth_ok, 0));
            }
            apply(separation::contains_refl(memory((&root->value)[0..1])));
            apply(separation::separate_restrict(at(statement(2).entry, r), memory((&root->value)[0..1]), statement(2).call(tree_depth_ok, 0).footprint, memory((&root->value)[0..1])));
            have root->value == at(statement(2).entry, root->value) by {
                preserve(memory((&root->value)[0..1]), statement(2).call(tree_depth_ok, 0));
            }
            step();
            have root->left == old(root->left) by { close(); }
            have root->right == old(root->right) by { close(); }
            let t = fold(tree_at(root), { model: old(t.model), left: l, right: r }) {
                requires root->value == value by {
                    rewrite(at(function.entry, value), at(function.entry, root->value));
                    close();
                }
            }
            close();
        },
    }
}
```

```expect
pass
```
