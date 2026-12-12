// General contracts for pinned Linux `lib/rbtree.c` `__rb_erase_color` and
// `rb_erase`: any node of a valid, parent-consistent red-black tree.
import click::separation;
verifying "inputs/lib/rbtree.c";
import "rbtree_erase_augmented.click";
import "rbtree_erase_color.click";

// The tree after erase-color repair of a deficit outcome.
function erase_repaired(outcome: EraseOutcome) -> RbTree {
    match outcome {
        EraseOutcome::Balanced(t) => t,
        EraseOutcome::Deficit(c) => erase_flips_red_all_result(c, RbTree::Empty),
    }
}

void __rb_erase_color(struct rb_node* parent, struct rb_root* root,
                      void (*augment_rotate)(struct rb_node* old, struct rb_node* new)) {
    consumes c: ctx_at(0, root);
    requires AugmentRotate(augment_rotate);
    requires parent != 0;
    requires c.model != Context::Top;
    requires ctx_node_is(c.model, parent) == 1;
    requires c.model == ctx_reroot(c.model, parent);
    requires ctx_rb(c.model, Nat::Succ(black_height(RbTree::Empty)), Color::Black) == 1;
    requires rb_tree_parent_consistent(plug(c.model, RbTree::Empty)) == 1;
    produces whole: rb_root_at(root);
    ensures whole.model == erase_flips_red_all_result(old(c.model), RbTree::Empty);
    ensures is_rb_root(whole.model) == 1;
    ensures rb_tree_parent_consistent(whole.model) == 1;
    ensures rb_inorder(whole.model) == rb_inorder(plug(old(c.model), RbTree::Empty));
} by {
    let { whole: whole } = step(____rb_erase_color, { c: c });
    step_until(function.exit);
}

void rb_erase(struct rb_node* node, struct rb_root* root) {
    consumes tree: rb_at(node);
    consumes up: ctx_at(node, root);
    requires tree.model != RbTree::Empty;
    requires is_rb(tree.model) == 1;
    requires ctx_rb(up.model, black_height(tree.model), rb_color(tree.model)) == 1;
    requires ctx_consistent(up.model, tree.model, 0) == 1;
    views dummy_callbacks.propagate;
    views dummy_callbacks.copy;
    views dummy_callbacks.rotate;
    produces node->__rb_parent_color;
    produces node->rb_left;
    produces node->rb_right;
    produces whole: rb_root_at(root);
    ensures whole.model == erase_repaired(erase_outcome(old(tree.model), old(up.model)));
    ensures is_rb_root(whole.model) == 1;
    ensures rb_tree_parent_consistent(whole.model) == 1;
    ensures rb_inorder(whole.model) == rb_inorder(plug(old(up.model), erase_splice(old(tree.model))));
    ensures rb_inorder(erase_splice(old(tree.model)))
        == list::append(rb_inorder(rb_left(old(tree.model))), rb_inorder(rb_right(old(tree.model))));
} by {
    apply(dummy_propagate_contract());
    apply(dummy_copy_contract());
    apply(dummy_rotate_contract());
    fold(erase_callbacks(&dummy_callbacks));
    step(); // Declare rebalance.
    let { out: out } = step(__rb_erase_augmented, { tree: tree, up: up });
    step(); // Store the returned rebalance pointer.
    match out.model {
        EraseOutcome::Balanced(t) => {
            have erase_out_rb(EraseOutcome::Balanced(t)) == 1 by { rewrite(EraseOutcome::Balanced(t), out.model); close(); }
            have is_rb_root(t) == 1 by { reveal(erase_out_rb(EraseOutcome::Balanced(t))); close(); }
            have erase_out_tree(EraseOutcome::Balanced(t)) == t by { reveal(erase_out_tree(EraseOutcome::Balanced(t))); close(); }
            have rb_tree_parent_consistent(t) == 1 by {
                rewrite(t, erase_out_tree(EraseOutcome::Balanced(t))); rewrite(EraseOutcome::Balanced(t), out.model); close();
            }
            have t == plug(old(up.model), erase_splice(old(tree.model))) by {
                rewrite(t, erase_out_tree(EraseOutcome::Balanced(t))); rewrite(EraseOutcome::Balanced(t), out.model); close();
            }
            have erase_repaired(erase_outcome(old(tree.model), old(up.model))) == t by {
                rewrite(erase_outcome(old(tree.model), old(up.model)), out.model);
                rewrite(out.model, EraseOutcome::Balanced(t));
                reveal(erase_repaired(EraseOutcome::Balanced(t))); close();
            }
            let { whole: whole } = unfold(out);
            have rebalance == 0;
            step(); // Skip repair.
            step_until(function.exit);
        },
        EraseOutcome::Deficit(c) => {
            have erase_out_rb(EraseOutcome::Deficit(c)) == 1 by { rewrite(EraseOutcome::Deficit(c), out.model); close(); }
            have ctx_rb(c, Nat::Succ(Nat::Zero), Color::Black) == 1 by { reveal(erase_out_rb(EraseOutcome::Deficit(c))); close(); }
            have ctx_rb(c, Nat::Succ(black_height(RbTree::Empty)), Color::Black) == 1 by {
                reveal(black_height(RbTree::Empty)); close();
            }
            have erase_out_tree(EraseOutcome::Deficit(c)) == plug(c, RbTree::Empty) by {
                reveal(erase_out_tree(EraseOutcome::Deficit(c))); close();
            }
            have rb_tree_parent_consistent(plug(c, RbTree::Empty)) == 1 by {
                rewrite(plug(c, RbTree::Empty), erase_out_tree(EraseOutcome::Deficit(c)));
                rewrite(EraseOutcome::Deficit(c), out.model); close();
            }
            have plug(c, RbTree::Empty) == plug(old(up.model), erase_splice(old(tree.model))) by {
                rewrite(plug(c, RbTree::Empty), erase_out_tree(EraseOutcome::Deficit(c)));
                rewrite(EraseOutcome::Deficit(c), out.model); close();
            }
            have erase_repaired(erase_outcome(old(tree.model), old(up.model))) == erase_flips_red_all_result(c, RbTree::Empty) by {
                rewrite(erase_outcome(old(tree.model), old(up.model)), out.model);
                rewrite(out.model, EraseOutcome::Deficit(c));
                reveal(erase_repaired(EraseOutcome::Deficit(c))); close();
            }
            let { deficit: deficit } = unfold(out);
            have rebalance != 0;
            step(); // Select the nonnull rebalance branch.
            let { whole: whole } = step(____rb_erase_color, { c: deficit });
            step_until(function.exit);
        },
    }
}

// Structural callback contract for the public header wrapper.
void rb_erase_augmented(struct rb_node* node, struct rb_root* root,
                        const struct rb_augment_callbacks* augment) {
    consumes tree: rb_at(node);
    consumes up: ctx_at(node, root);
    requires tree.model != RbTree::Empty;
    requires is_rb(tree.model) == 1;
    requires ctx_rb(up.model, black_height(tree.model), rb_color(tree.model)) == 1;
    requires ctx_consistent(up.model, tree.model, 0) == 1;
    views erase_callbacks(augment);
    produces node->__rb_parent_color;
    produces node->rb_left;
    produces node->rb_right;
    produces whole: rb_root_at(root);
    ensures whole.model == erase_repaired(erase_outcome(old(tree.model), old(up.model)));
    ensures is_rb_root(whole.model) == 1;
    ensures rb_tree_parent_consistent(whole.model) == 1;
    ensures rb_inorder(whole.model) == rb_inorder(plug(old(up.model), erase_splice(old(tree.model))));
    ensures rb_inorder(erase_splice(old(tree.model)))
        == list::append(rb_inorder(rb_left(old(tree.model))), rb_inorder(rb_right(old(tree.model))));
} by {
    step(); // Declare rebalance.
    with(erase_callbacks(augment)) {
        have separate(tree, memory(*augment)) by close();
        have separate(up, memory(*augment)) by close();
        apply(click::separation::separate_star(tree, up, memory(*augment)));
    }
    let { out: out } = step(__rb_erase_augmented, { tree: tree, up: up });
    step(); // Store the returned rebalance pointer.
    match out.model {
        EraseOutcome::Balanced(t) => {
            have erase_out_rb(EraseOutcome::Balanced(t)) == 1 by { rewrite(EraseOutcome::Balanced(t), out.model); close(); }
            have is_rb_root(t) == 1 by { reveal(erase_out_rb(EraseOutcome::Balanced(t))); close(); }
            have erase_out_tree(EraseOutcome::Balanced(t)) == t by { reveal(erase_out_tree(EraseOutcome::Balanced(t))); close(); }
            have rb_tree_parent_consistent(t) == 1 by {
                rewrite(t, erase_out_tree(EraseOutcome::Balanced(t))); rewrite(EraseOutcome::Balanced(t), out.model); close();
            }
            have t == plug(old(up.model), erase_splice(old(tree.model))) by {
                rewrite(t, erase_out_tree(EraseOutcome::Balanced(t))); rewrite(EraseOutcome::Balanced(t), out.model); close();
            }
            have erase_repaired(erase_outcome(old(tree.model), old(up.model))) == t by {
                rewrite(erase_outcome(old(tree.model), old(up.model)), out.model);
                rewrite(out.model, EraseOutcome::Balanced(t));
                reveal(erase_repaired(EraseOutcome::Balanced(t))); close();
            }
            let { whole: whole } = unfold(out);
            have rebalance == 0;
            step(); // Skip repair.
            step_until(function.exit);
        },
        EraseOutcome::Deficit(c) => {
            have erase_out_rb(EraseOutcome::Deficit(c)) == 1 by { rewrite(EraseOutcome::Deficit(c), out.model); close(); }
            have ctx_rb(c, Nat::Succ(Nat::Zero), Color::Black) == 1 by { reveal(erase_out_rb(EraseOutcome::Deficit(c))); close(); }
            have ctx_rb(c, Nat::Succ(black_height(RbTree::Empty)), Color::Black) == 1 by {
                reveal(black_height(RbTree::Empty)); close();
            }
            have erase_out_tree(EraseOutcome::Deficit(c)) == plug(c, RbTree::Empty) by {
                reveal(erase_out_tree(EraseOutcome::Deficit(c))); close();
            }
            have rb_tree_parent_consistent(plug(c, RbTree::Empty)) == 1 by {
                rewrite(plug(c, RbTree::Empty), erase_out_tree(EraseOutcome::Deficit(c)));
                rewrite(EraseOutcome::Deficit(c), out.model); close();
            }
            have plug(c, RbTree::Empty) == plug(old(up.model), erase_splice(old(tree.model))) by {
                rewrite(plug(c, RbTree::Empty), erase_out_tree(EraseOutcome::Deficit(c)));
                rewrite(EraseOutcome::Deficit(c), out.model); close();
            }
            have erase_repaired(erase_outcome(old(tree.model), old(up.model))) == erase_flips_red_all_result(c, RbTree::Empty) by {
                rewrite(erase_outcome(old(tree.model), old(up.model)), out.model);
                rewrite(out.model, EraseOutcome::Deficit(c));
                reveal(erase_repaired(EraseOutcome::Deficit(c))); close();
            }
            let { deficit: deficit } = unfold(out);
            have rebalance != 0;
            apply(ctx_reroot_fixed(c, rebalance));
            step(); // Select the nonnull rebalance branch.
            with(erase_callbacks(augment)) {
                have separate(deficit, memory(*augment)) by close();
                let { whole: whole } = step(__rb_erase_color, { c: deficit });
                step_until(function.exit);
            }
        },
    }
}
