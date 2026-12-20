// A black-parent exit restores any sized subtree through its owned context.
verifying "rb_insert_augmented.c" as insert;
verifying "rbtree_size_compute.c";
verifying "rbtree_size_copy.c";
import "rbtree_size_context_resources.click";

function sized_stop_parent_black(ctx: SizedContext) -> int32 {
    match ctx {
        SizedContext::Top => 0,
        SizedContext::Left(node, parent, color, value, sibling, up) => color_bit(color),
        SizedContext::Right(node, parent, color, value, sibling, up) => color_bit(color),
    }
}
resource sized_stop_root_link(root: struct rb_root*) {
    field node: struct rb_node*;
    owns root->rb_node;
    fact root->rb_node == node;
}

resource sized_stop_at(node: struct rb_node*, root: struct rb_root*) {
    field model: SizedTree;
    field context: SizedContext;
    match model {
        SizedTree::Empty => { fact 0 == 1; },
        SizedTree::Node(identity, ancestor, shade, value, left_model, right_model) => {
            owns root->rb_node;
            owns tree: sized_at(node);
            owns path: sized_context_at(node, root->rb_node, 0, value);
            fact tree.model == model;
            fact path.model == context;
            fact identity == node;
            fact ancestor == sized_context_parent(context, 0);
            fact shade == Color::Red;
            fact sized_stop_parent_black(context) == 1;
        },
    }
}

void insert::__rb_insert(struct rb_node* node, struct rb_root* root,
                        void (*augment_rotate)(struct rb_node*, struct rb_node*)) {
    consumes state: sized_stop_at(node, root);
    produces root->rb_node;
    produces whole: sized_at(old(root->rb_node));
    ensures root->rb_node == old(root->rb_node);
    ensures whole.model == sized_plug(old(state.context), old(state.model));
    ensures sized_parent_is(whole.model, 0) == 1;
} by {
    match state.model {
        SizedTree::Empty => { unfold(state); close(); },
        SizedTree::Node(identity, ancestor, original_shade, value, left_model, right_model) => {
            let { tree: tree, path: path } = unfold(state);
            have path.model == old(state.context) by { close(); }
            have tree.model == old(state.model) by { close(); }
            match path.model {
                SizedContext::Top => {
                    have sized_stop_parent_black(path.model) != 1 by {
                        rewrite(path.model, SizedContext::Top);
                        reveal(sized_stop_parent_black(SizedContext::Top));
                        rewrite(sized_stop_parent_black(SizedContext::Top), (0 as int32)); close();
                    }
                    close();
                },
                SizedContext::Left(a, above, shade, count, sibling_model, up_model) => {
                    have sized_context_parent(path.model, 0) == a by {
                        rewrite(path.model, SizedContext::Left(a, above, shade, count, sibling_model, up_model));
                        reveal(sized_context_parent(SizedContext::Left(a, above, shade, count, sibling_model, up_model), 0));
                        rewrite(sized_context_parent(SizedContext::Left(a, above, shade, count, sibling_model, up_model), 0), a); close();
                    }
                    have ancestor == a by { close(); }
                    have color_bit(shade) == 1 by {
                        reveal(sized_stop_parent_black(SizedContext::Left(a, above, shade, count, sibling_model, up_model)));
                        rewrite(color_bit(shade), sized_stop_parent_black(SizedContext::Left(a, above, shade, count, sibling_model, up_model)));
                        rewrite(SizedContext::Left(a, above, shade, count, sibling_model, up_model), path.model); close();
                    }
                    have tree.model == SizedTree::Node(node, a, Color::Red, value, left_model, right_model) by {
                        rewrite(node, identity);
                        rewrite(a, ancestor);
                        rewrite(Color::Red, original_shade); close();
                    }
                    let { metadata: metadata, left: left, right: right } = unfold(tree);
                    reveal(color_bit(Color::Red));
                    have node->__rb_parent_color == address(a) by {
                        rewrite(node->__rb_parent_color, address(a) + (node->__rb_parent_color & 1));
                        rewrite((node->__rb_parent_color & 1), color_bit(Color::Red));
                        rewrite(color_bit(Color::Red), 0); close();
                    }
                    have ((node->__rb_parent_color & ~3) as (struct rb_node *)) == a by { close(); }
                    let tree = fold(sized_at(node), { model: SizedTree::Node(node, a, Color::Red, value, left_model, right_model), metadata: metadata, left: left, right: right });
                    let entry_link = fold(sized_stop_root_link(root), { node: old(root->rb_node) });
                    step(); step(); step(); step();
                    unfold(entry_link);
                    have root->rb_node == old(root->rb_node) by close();
                    have a == sized_context_parent(SizedContext::Left(a, above, shade, count, sibling_model, up_model), 0) by {
                        reveal(sized_context_parent(SizedContext::Left(a, above, shade, count, sibling_model, up_model), 0));
                        rewrite(sized_context_parent(SizedContext::Left(a, above, shade, count, sibling_model, up_model), 0), a); close();
                    }
                    let state = fold(sized_stop_at(node, root), {
                        model: SizedTree::Node(node, a, Color::Red, value, left_model, right_model),
                        context: SizedContext::Left(a, above, shade, count, sibling_model, up_model),
                        tree: tree, path: path
                    });
                    step(); // Declare tmp before the loop.
                    loop {
                        owns state: sized_stop_at(node, root);
                        decreases 0;
                        invariant node == old(node);
                        invariant root->rb_node == old(root->rb_node);
                        invariant parent == a;
                        invariant state.model == old(state.model);
                        invariant state.context == old(state.context);
                        invariant state.context == SizedContext::Left(a, above, shade, count, sibling_model, up_model);
                        invariant color_bit(shade) == 1;
                        initialize by close();
                        maintain by {
                            let { tree: tree, path: path } = unfold(state);
                            have root->rb_node == old(root->rb_node) by close();
                            let { metadata: parent_size, sibling: sibling, up: up } = unfold(path);
                            have (a->__rb_parent_color & 1) == 1 by {
                                rewrite((a->__rb_parent_color & 1), color_bit(shade));
                                rewrite(color_bit(shade), 1); close();
                            }
                            let path = fold(sized_context_at(node, root->rb_node, 0, value), {
                                model: SizedContext::Left(a, above, shade, count, sibling_model, up_model),
                                metadata: parent_size, sibling: sibling, up: up
                            });
                            let loop_link = fold(sized_stop_root_link(root), { node: old(root->rb_node) });
                            step(); step(); step();
                            unfold(loop_link);
                            have root->rb_node == old(root->rb_node) by close();
                            have a == sized_context_parent(SizedContext::Left(a, above, shade, count, sibling_model, up_model), 0) by {
                                reveal(sized_context_parent(SizedContext::Left(a, above, shade, count, sibling_model, up_model), 0));
                                rewrite(sized_context_parent(SizedContext::Left(a, above, shade, count, sibling_model, up_model), 0), a); close();
                            }
                            let state = fold(sized_stop_at(node, root), {
                                model: SizedTree::Node(node, a, Color::Red, value, left_model, right_model),
                                context: SizedContext::Left(a, above, shade, count, sibling_model, up_model),
                                tree: tree, path: path
                            });
                            step();
                        }
                    }
                    let { tree: tree, path: path } = unfold(state);
                    have node == old(node) by { close(); }
                    have sized_parent_is(tree.model, sized_context_parent(path.model, 0)) == 1 by {
                        rewrite(tree.model, SizedTree::Node(node, a, Color::Red, value, left_model, right_model));
                        reveal(sized_parent_is(SizedTree::Node(node, a, Color::Red, value, left_model, right_model), sized_context_parent(path.model, 0)));
                        rewrite(sized_parent_is(SizedTree::Node(node, a, Color::Red, value, left_model, right_model), sized_context_parent(path.model, 0)), ((if a == sized_context_parent(path.model, 0) { 1 } else { 0 }) as int32));
                        deduce(sized_context_parent(path.model, 0) == a);
                    }
                    have sized_value(tree.model) == value by {
                        rewrite(tree.model, SizedTree::Node(node, a, Color::Red, value, left_model, right_model));
                        reveal(sized_value(SizedTree::Node(node, a, Color::Red, value, left_model, right_model)));
                        rewrite(sized_value(SizedTree::Node(node, a, Color::Red, value, left_model, right_model)), (value as int32)); close();
                    }
                    have root->rb_node == old(root->rb_node) by close();
                    let exit_link = fold(sized_stop_root_link(root), { node: old(root->rb_node) });
                    let { whole: whole } = restore_sized_context(node, old(root->rb_node), 0, value, { path: path, sub: tree });
                    have whole.model == sized_plug(old(state.context), old(state.model)) by { close(); }
                    step_until(function.exit);
                    unfold(exit_link);
                    have root->rb_node == old(root->rb_node) by close();
                },
                SizedContext::Right(a, above, shade, count, sibling_model, up_model) => {
                    have sized_context_parent(path.model, 0) == a by {
                        rewrite(path.model, SizedContext::Right(a, above, shade, count, sibling_model, up_model));
                        reveal(sized_context_parent(SizedContext::Right(a, above, shade, count, sibling_model, up_model), 0));
                        rewrite(sized_context_parent(SizedContext::Right(a, above, shade, count, sibling_model, up_model), 0), a); close();
                    }
                    have ancestor == a by { close(); }
                    have color_bit(shade) == 1 by {
                        reveal(sized_stop_parent_black(SizedContext::Right(a, above, shade, count, sibling_model, up_model)));
                        rewrite(color_bit(shade), sized_stop_parent_black(SizedContext::Right(a, above, shade, count, sibling_model, up_model)));
                        rewrite(SizedContext::Right(a, above, shade, count, sibling_model, up_model), path.model); close();
                    }
                    have tree.model == SizedTree::Node(node, a, Color::Red, value, left_model, right_model) by {
                        rewrite(node, identity);
                        rewrite(a, ancestor);
                        rewrite(Color::Red, original_shade); close();
                    }
                    let { metadata: metadata, left: left, right: right } = unfold(tree);
                    reveal(color_bit(Color::Red));
                    have node->__rb_parent_color == address(a) by {
                        rewrite(node->__rb_parent_color, address(a) + (node->__rb_parent_color & 1));
                        rewrite((node->__rb_parent_color & 1), color_bit(Color::Red));
                        rewrite(color_bit(Color::Red), 0); close();
                    }
                    have ((node->__rb_parent_color & ~3) as (struct rb_node *)) == a by { close(); }
                    let tree = fold(sized_at(node), { model: SizedTree::Node(node, a, Color::Red, value, left_model, right_model), metadata: metadata, left: left, right: right });
                    let entry_link = fold(sized_stop_root_link(root), { node: old(root->rb_node) });
                    step(); step(); step(); step();
                    unfold(entry_link);
                    have root->rb_node == old(root->rb_node) by close();
                    have a == sized_context_parent(SizedContext::Right(a, above, shade, count, sibling_model, up_model), 0) by {
                        reveal(sized_context_parent(SizedContext::Right(a, above, shade, count, sibling_model, up_model), 0));
                        rewrite(sized_context_parent(SizedContext::Right(a, above, shade, count, sibling_model, up_model), 0), a); close();
                    }
                    let state = fold(sized_stop_at(node, root), {
                        model: SizedTree::Node(node, a, Color::Red, value, left_model, right_model),
                        context: SizedContext::Right(a, above, shade, count, sibling_model, up_model),
                        tree: tree, path: path
                    });
                    step(); // Declare tmp before the loop.
                    loop {
                        owns state: sized_stop_at(node, root);
                        decreases 0;
                        invariant node == old(node);
                        invariant root->rb_node == old(root->rb_node);
                        invariant parent == a;
                        invariant state.model == old(state.model);
                        invariant state.context == old(state.context);
                        invariant state.context == SizedContext::Right(a, above, shade, count, sibling_model, up_model);
                        invariant color_bit(shade) == 1;
                        initialize by close();
                        maintain by {
                            let { tree: tree, path: path } = unfold(state);
                            have root->rb_node == old(root->rb_node) by close();
                            let { metadata: parent_size, sibling: sibling, up: up } = unfold(path);
                            have (a->__rb_parent_color & 1) == 1 by {
                                rewrite((a->__rb_parent_color & 1), color_bit(shade));
                                rewrite(color_bit(shade), 1); close();
                            }
                            let path = fold(sized_context_at(node, root->rb_node, 0, value), {
                                model: SizedContext::Right(a, above, shade, count, sibling_model, up_model),
                                metadata: parent_size, sibling: sibling, up: up
                            });
                            let loop_link = fold(sized_stop_root_link(root), { node: old(root->rb_node) });
                            step(); step(); step();
                            unfold(loop_link);
                            have root->rb_node == old(root->rb_node) by close();
                            have a == sized_context_parent(SizedContext::Right(a, above, shade, count, sibling_model, up_model), 0) by {
                                reveal(sized_context_parent(SizedContext::Right(a, above, shade, count, sibling_model, up_model), 0));
                                rewrite(sized_context_parent(SizedContext::Right(a, above, shade, count, sibling_model, up_model), 0), a); close();
                            }
                            let state = fold(sized_stop_at(node, root), {
                                model: SizedTree::Node(node, a, Color::Red, value, left_model, right_model),
                                context: SizedContext::Right(a, above, shade, count, sibling_model, up_model),
                                tree: tree, path: path
                            });
                            step();
                        }
                    }
                    let { tree: tree, path: path } = unfold(state);
                    have node == old(node) by { close(); }
                    have sized_parent_is(tree.model, sized_context_parent(path.model, 0)) == 1 by {
                        rewrite(tree.model, SizedTree::Node(node, a, Color::Red, value, left_model, right_model));
                        reveal(sized_parent_is(SizedTree::Node(node, a, Color::Red, value, left_model, right_model), sized_context_parent(path.model, 0)));
                        rewrite(sized_parent_is(SizedTree::Node(node, a, Color::Red, value, left_model, right_model), sized_context_parent(path.model, 0)), ((if a == sized_context_parent(path.model, 0) { 1 } else { 0 }) as int32));
                        deduce(sized_context_parent(path.model, 0) == a);
                    }
                    have sized_value(tree.model) == value by {
                        rewrite(tree.model, SizedTree::Node(node, a, Color::Red, value, left_model, right_model));
                        reveal(sized_value(SizedTree::Node(node, a, Color::Red, value, left_model, right_model)));
                        rewrite(sized_value(SizedTree::Node(node, a, Color::Red, value, left_model, right_model)), (value as int32)); close();
                    }
                    have root->rb_node == old(root->rb_node) by close();
                    let exit_link = fold(sized_stop_root_link(root), { node: old(root->rb_node) });
                    let { whole: whole } = restore_sized_context(node, old(root->rb_node), 0, value, { path: path, sub: tree });
                    have whole.model == sized_plug(old(state.context), old(state.model)) by { close(); }
                    step_until(function.exit);
                    unfold(exit_link);
                    have root->rb_node == old(root->rb_node) by close();
                },
            }
        },
    }
}

void insert::__rb_insert_augmented(struct rb_node* node, struct rb_root* root,
                        void (*augment_rotate)(struct rb_node*, struct rb_node*)) {
    consumes state: sized_stop_at(node, root);
    produces root->rb_node;
    produces whole: sized_at(old(root->rb_node));
    ensures root->rb_node == old(root->rb_node);
    ensures whole.model == sized_plug(old(state.context), old(state.model));
    ensures sized_parent_is(whole.model, 0) == 1;
} by {
    let { whole: whole } = step(insert::__rb_insert, { state: state });
}

void insert::rb_insert_augmented(struct rb_node* node, struct rb_root* root,
                         const struct rb_augment_callbacks* augment) {
    views augment->rotate;
    consumes state: sized_stop_at(node, root);
    produces root->rb_node;
    produces whole: sized_at(old(root->rb_node));
    ensures root->rb_node == old(root->rb_node);
    ensures whole.model == sized_plug(old(state.context), old(state.model));
    ensures sized_parent_is(whole.model, 0) == 1;
} by {
    have separate(state, memory(augment->rotate)) by close();
    let { whole: whole } = step(insert::__rb_insert_augmented, { state: state });
}
