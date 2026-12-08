verifying "rb_erase_augmented.c";
import "../rbtree-erase/rbtree_erase_leaf_wrapper.click";
import "rbtree_erase_color.click";

void rb_erase_augmented(struct rb_node* node, struct rb_root* root,
                        const struct rb_augment_callbacks* augment) {
    consumes tree: rb_at(node);
    consumes up: ctx_at(node, root);
    requires tree.model != RbTree::Empty;
    requires rb_left(tree.model) == RbTree::Empty;
    requires rb_right(tree.model) == RbTree::Empty;
    requires ctx_rb(up.model, black_height(tree.model), rb_color(tree.model)) == 1;
    requires ctx_consistent(up.model, tree.model, 0) == 1;
    views erase_callbacks(augment);
    produces node->__rb_parent_color;
    produces node->rb_left;
    produces node->rb_right;
    produces whole: rb_root_at(root);
    ensures whole.model == erase_leaf_result(old(up.model), rb_color(old(tree.model)));
    ensures is_rb_root(whole.model) == 1;
    ensures rb_tree_parent_consistent(whole.model) == 1;
    ensures rb_inorder(whole.model) == rb_inorder(plug(old(up.model), RbTree::Empty));
} by {
    step(); // Declare rebalance before its initializer call.
    with(erase_callbacks(augment)) {
        have separate(tree, memory(*augment)) by close();
        have separate(up, memory(*augment)) by close();
        apply(click::separation::separate_star(tree, up, memory(*augment)));
    }
    let { hole: hole, remaining: deficit } = step(__rb_erase_augmented, { tree: tree, up: up });
    apply(plug_parent_consistent_transport(deficit.model, RbTree::Empty, 0));
    have rb_tree_parent_consistent(plug(deficit.model, RbTree::Empty)) == 1 by {
        reveal(rb_tree_parent_consistent(plug(deficit.model, RbTree::Empty))); close();
    }
    step(); // Assign the returned rebalance pointer.
    if rebalance != 0 {
        have deficit.model != Context::Top;
        have ctx_node_is(deficit.model, rebalance) == 1;
        have ctx_rb(deficit.model, Nat::Succ(Nat::Zero), Color::Black) == 1;
        have ctx_rb(deficit.model, Nat::Succ(black_height(RbTree::Empty)), Color::Black) == 1 by {
            reveal(black_height(RbTree::Empty)); close();
        }
        have erase_leaf_result(old(up.model), rb_color(old(tree.model))) == erase_flips_red_all_result(deficit.model, RbTree::Empty);
        unfold(hole);
        step(); // Select the nonnull rebalance branch.
        with(erase_callbacks(augment)) {
            have separate(deficit, memory(*augment)) by close();
            let repair = statement(1).statement(0).entry;
            let { whole: whole } = step(__rb_erase_color, { c: deficit });
            have whole.model == erase_flips_red_all_result(at(repair, deficit.model), RbTree::Empty);
            have erase_leaf_result(old(up.model), rb_color(old(tree.model))) == erase_flips_red_all_result(at(repair, deficit.model), RbTree::Empty);
            have rb_inorder(whole.model) == rb_inorder(plug(at(repair, deficit.model), RbTree::Empty));
            have at(repair, deficit.model) == old(up.model);
            step_until(function.exit);
        }
    } else {
        have rebalance == 0;
        have is_rb_root(plug(deficit.model, RbTree::Empty)) == 1;
        have erase_leaf_result(old(up.model), rb_color(old(tree.model))) == plug(deficit.model, RbTree::Empty);
        have rb_tree_parent_consistent(plug(deficit.model, hole.model)) == 1 by { rewrite(hole.model, RbTree::Empty); close(); }
        let { whole: whole } = refold_to_root(0, root, { c: deficit, t: hole });
        have whole.model == plug(old(up.model), RbTree::Empty) by {
            rewrite(whole.model, plug(at(statement(1).entry, deficit.model), at(statement(1).entry, hole.model)));
            rewrite(at(statement(1).entry, hole.model), RbTree::Empty);
            rewrite(at(statement(1).entry, deficit.model), old(up.model)); close();
        }
        have whole.model == erase_leaf_result(old(up.model), rb_color(old(tree.model))) by {
            rewrite(whole.model, plug(old(up.model), RbTree::Empty));
            rewrite(erase_leaf_result(old(up.model), rb_color(old(tree.model))), plug(at(statement(1).entry, deficit.model), RbTree::Empty));
            rewrite(old(up.model), at(statement(1).entry, deficit.model)); close();
        }
        have is_rb_root(whole.model) == 1 by {
            rewrite(whole.model, plug(old(up.model), RbTree::Empty));
            rewrite(old(up.model), at(statement(1).entry, deficit.model)); close();
        }
        have rb_tree_parent_consistent(whole.model) == 1 by {
            rewrite(whole.model, plug(old(up.model), RbTree::Empty));
            rewrite(old(up.model), at(statement(1).entry, deficit.model)); close();
        }
        step_until(function.exit);
    }
}
