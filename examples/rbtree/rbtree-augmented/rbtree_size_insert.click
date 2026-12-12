// Root-only insertion boundary: no rotation callback is invoked.
// The child subtrees may be nonempty; their cached sizes remain owned and valid.
verifying "rb_insert_augmented.c";
verifying "rbtree_size_copy.c";
verifying "rbtree_size_compute.c";
import "rbtree_size_recolor.click";

theorem sized_recolor_preserves_model_fields(before: SizedTree, after: SizedTree,
    identity: struct rb_node*, previous_parent: struct rb_node*, parent: struct rb_node*,
    value: int32, left: SizedTree, right: SizedTree) {
    requires before == SizedTree::Node(identity, previous_parent, Color::Red, value, left, right);
    requires after == SizedTree::Node(identity, parent, Color::Black, value, left, right);
    requires parent == previous_parent;
    ensures sized_recolor(before, Color::Black) == after by {
        rewrite(after, SizedTree::Node(identity, parent, Color::Black, value, left, right));
        rewrite(parent, previous_parent);
        rewrite(sized_recolor(before, Color::Black),
            sized_recolor(SizedTree::Node(identity, previous_parent, Color::Red, value, left, right), Color::Black));
        reveal(sized_recolor(SizedTree::Node(identity, previous_parent, Color::Red, value, left, right), Color::Black));
        close();
    }
}

contract void InsertSizedRoot(struct rb_node* node, struct rb_root* root,
                  void (*augment_rotate)(struct rb_node*, struct rb_node*)) {
    owns root->rb_node;
    owns tree: sized_at(node);
    requires root->rb_node == node;
    requires tree.model == SizedTree::Node(node, 0, Color::Red, sized_value(tree.model), sized_left(tree.model), sized_right(tree.model));
    ensures root->rb_node == node;
    ensures tree.model == sized_recolor(old(tree.model), Color::Black);
}

void __rb_insert(struct rb_node* node, struct rb_root* root,
                  void (*augment_rotate)(struct rb_node*, struct rb_node*)) {
    owns root->rb_node;
    owns tree: sized_at(node);
    requires root->rb_node == node;
    requires tree.model == SizedTree::Node(node, 0, Color::Red, sized_value(tree.model), sized_left(tree.model), sized_right(tree.model));
    ensures root->rb_node == node;
    ensures tree.model == sized_recolor(old(tree.model), Color::Black);
} by {
    let { metadata: metadata, left: left, right: right } = unfold(tree);
    reveal(color_bit(Color::Red));
    have (node->__rb_parent_color & 1) == 0 by {
        rewrite((node->__rb_parent_color & 1), color_bit(Color::Red));
        rewrite(color_bit(Color::Red), 0);
        close();
    }
    have node->__rb_parent_color == 0 by {
        rewrite(node->__rb_parent_color, address(0) + (node->__rb_parent_color & 1));
        rewrite((node->__rb_parent_color & 1), 0);
        close();
    }
    step_until(loop(0).entry);
    have ((node->__rb_parent_color & ~3) as (struct rb_node *)) == 0 by {
        rewrite(node->__rb_parent_color, 0u64);
        close();
    }
    let tree = fold(sized_at(node), { model: old(tree.model), metadata: metadata, left: left, right: right }) {
        requires sized_parent_is(sized_left(old(tree.model)), node) == 1 by close();
        requires sized_parent_is(sized_right(old(tree.model)), node) == 1 by close();
        requires to_integer(sized_value(old(tree.model))) ==
            1 + to_integer(sized_value(sized_left(old(tree.model)))) +
                to_integer(sized_value(sized_right(old(tree.model)))) by close();
    };
    loop {
        owns root->rb_node;
        owns tree: sized_at(node);
        decreases 0;
        invariant parent == 0;
        invariant node == old(node);
        invariant root->rb_node == node;
        invariant tree.model == old(tree.model);
        invariant old(tree.model) == SizedTree::Node(node, 0, Color::Red, sized_value(old(tree.model)), sized_left(old(tree.model)), sized_right(old(tree.model)));
        invariant tree.model == SizedTree::Node(node, 0, Color::Red, sized_value(tree.model), sized_left(tree.model), sized_right(tree.model));
        initialize by close();
        maintain by {
            let { metadata: metadata, left: left, right: right } = unfold(tree);
            have separate(memory(node->__rb_parent_color), memory(root->rb_node)) by close();
            step(); step();
            have separate(loop(0).statement(0).statement(0).footprint, memory(root->rb_node)) by close();
            have root->rb_node == at(loop(0).statement(0).statement(0).entry, root->rb_node) by {
                preserve(memory(root->rb_node), loop(0).statement(0).statement(0));
            }
            have root->rb_node == node by close();
            have node->__rb_parent_color == 1 by close();
            have (node->__rb_parent_color & 1) == color_bit(Color::Black) by {
                rewrite(node->__rb_parent_color, 1u64);
                reveal(color_bit(Color::Black));
                close();
            }
            have ((node->__rb_parent_color & ~3) as (struct rb_node *)) == 0 by {
                rewrite(node->__rb_parent_color, 1u64);
                close();
            }
            let tree = fold(sized_at(node), {
                model: SizedTree::Node(node, parent, Color::Black, sized_value(old(tree.model)), sized_left(old(tree.model)), sized_right(old(tree.model))),
                metadata: metadata, left: left, right: right
            }) {
                requires aligned(parent, 8) by close();
                requires node->__rb_parent_color == address(parent) + (node->__rb_parent_color & 1) by close();
            };
            apply(sized_recolor_preserves_model_fields(old(tree.model), tree.model, node, 0, parent,
                sized_value(old(tree.model)), sized_left(old(tree.model)), sized_right(old(tree.model))));
            step();
        }
    }
    have node == old(node) by { close(); }
}

theorem sized_insert_root()
executes __rb_insert(struct rb_node* node, struct rb_root* root,
                    void (*augment_rotate)(struct rb_node*, struct rb_node*)) {
    ensures InsertSizedRoot(&__rb_insert) as { tree: tree } by {
        step(__rb_insert, { tree: tree }) {
            requires root->rb_node == node by close();
            requires tree.model == SizedTree::Node(node, 0, Color::Red,
                sized_value(tree.model), sized_left(tree.model), sized_right(tree.model)) by close();
        }
        close();
    }
}

// These wrappers accept any typed rotation pointer, including the writable
// size callback: the root-only path never calls it.
void __rb_insert_augmented(struct rb_node* node, struct rb_root* root,
                  void (*augment_rotate)(struct rb_node*, struct rb_node*)) {
    owns root->rb_node;
    owns tree: sized_at(node);
    requires root->rb_node == node;
    requires tree.model == SizedTree::Node(node, 0, Color::Red, sized_value(tree.model), sized_left(tree.model), sized_right(tree.model));
    ensures root->rb_node == node;
    ensures tree.model == sized_recolor(old(tree.model), Color::Black);
} by {
    step(__rb_insert, { tree: tree });
}

void rb_insert_augmented(struct rb_node* node, struct rb_root* root,
                  const struct rb_augment_callbacks* augment) {
    views augment->rotate;
    owns root->rb_node;
    owns tree: sized_at(node);
    requires root->rb_node == node;
    requires tree.model == SizedTree::Node(node, 0, Color::Red, sized_value(tree.model), sized_left(tree.model), sized_right(tree.model));
    ensures root->rb_node == node;
    ensures tree.model == sized_recolor(old(tree.model), Color::Black);
} by {
    have separate(memory(root->rb_node), memory(augment->rotate)) by close();
    have separate(tree, memory(augment->rotate)) by close();
    apply(click::separation::separate_star(memory(root->rb_node), tree, memory(augment->rotate)));
    step(__rb_insert_augmented, { tree: tree });
}
