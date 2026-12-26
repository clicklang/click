// Two writable insertion callbacks: a left-right three-node rotation at the root.
verifying "rb_insert_augmented.c" as insert;
verifying "rbtree_size_rotate.c";
verifying "rbtree_size_copy.c";
verifying "rbtree_size_compute.c";
import "rbtree_size_rotate_model.click";
import "rbtree_size_model_unique.click";
import "rbtree_size_reparent_preserve_color_call.click";
import "rbtree_size_rotate_root_parents.click";

spec enum SizedInsertDoublePhase {
    Before(struct rb_node*, struct rb_node*),
    After(struct rb_node*, struct rb_node*),
}

function sized_double_pending(phase: SizedInsertDoublePhase) -> int32 {
    match phase {
        SizedInsertDoublePhase::Before(g, p) => 1,
        SizedInsertDoublePhase::After(g, p) => 0,
    }
}

function sized_double_finish(phase: SizedInsertDoublePhase) -> SizedInsertDoublePhase {
    match phase {
        SizedInsertDoublePhase::Before(g, p) => SizedInsertDoublePhase::After(g, p),
        SizedInsertDoublePhase::After(g, p) => SizedInsertDoublePhase::After(g, p),
    }
}

function sized_double_before(g: struct rb_node*, p: struct rb_node*, n: struct rb_node*) -> SizedTree {
    SizedTree::Node(g, 0, Color::Black, 3,
        SizedTree::Node(p, g, Color::Red, 2,
            SizedTree::Empty, SizedTree::Node(n, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty)
}

function sized_double_after(g: struct rb_node*, p: struct rb_node*, n: struct rb_node*) -> RbTree {
    RbTree::Node(n, 0, Color::Black,
        RbTree::Node(p, n, Color::Red, RbTree::Empty, RbTree::Empty),
        RbTree::Node(g, n, Color::Red, RbTree::Empty, RbTree::Empty))
}

function sized_double_expected(phase: SizedInsertDoublePhase, node: struct rb_node*) -> RbTree {
    match phase {
        SizedInsertDoublePhase::Before(g, p) => sized_double_after(g, p, node),
        SizedInsertDoublePhase::After(g, p) => sized_double_after(g, p, node),
    }
}

resource sized_insert_double_at(node: struct rb_node*, root: struct rb_root*) {
    field phase: SizedInsertDoublePhase;
    field model: SizedTree;
    match phase {
        SizedInsertDoublePhase::Before(g, p) => {
            owns root->rb_node;
            owns tree: sized_at(g);
            fact root->rb_node == g;
            fact tree.model == model;
            fact model == sized_double_before(g, p, node);
        },
        SizedInsertDoublePhase::After(g, p) => {
            owns root->rb_node;
            owns tree: sized_at(node);
            fact root->rb_node == node;
            fact tree.model == model;
        },
    }
}

void insert::__rb_insert(struct rb_node* node, struct rb_root* root,
                  void (*augment_rotate)(struct rb_node*, struct rb_node*)) {
    requires RotateTreeRight(augment_rotate);
    requires RotateTreeLeft(augment_rotate);
    owns state: sized_insert_double_at(node, root);
    requires sized_double_pending(state.phase) == 1;
    ensures state.phase == sized_double_finish(old(state.phase));
    ensures sized_shape(state.model) == sized_double_expected(old(state.phase), node);
} by {
    match state.phase {
        SizedInsertDoublePhase::After(g, p) => {
            have sized_double_pending(state.phase) != 1 by {
                rewrite(state.phase, SizedInsertDoublePhase::After(g, p));
                reveal(sized_double_pending(SizedInsertDoublePhase::After(g, p)));
                rewrite(sized_double_pending(SizedInsertDoublePhase::After(g, p)), (0 as int32)); close();
            }
            close();
        },
        SizedInsertDoublePhase::Before(g, p) => {
            let { tree: tree } = unfold(state);
            reveal(sized_double_before(g, p, node));
            have tree.model == SizedTree::Node(g, 0, Color::Black, 3,
                SizedTree::Node(p, g, Color::Red, 2,
                    SizedTree::Empty, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty) by {
                rewrite(tree.model, sized_double_before(g, p, node));
                reveal(sized_double_before(g, p, node));
                rewrite(sized_double_before(g, p, node), SizedTree::Node(g, 0, Color::Black(), 3, SizedTree::Node(p, g, Color::Red(), 2, SizedTree::Empty(), SizedTree::Node(node, p, Color::Red(), 1, SizedTree::Empty(), SizedTree::Empty())), SizedTree::Empty())); close();
            }
            let { metadata: g_size, left: parent_tree, right: g_right } = unfold(tree);
            let { metadata: p_size, left: p_left, right: focus } = unfold(parent_tree);
            let { metadata: n_size, left: n_left, right: n_right } = unfold(focus);
            reveal(color_bit(Color::Red));
            have (node->__rb_parent_color & 1) == 0 by {
                rewrite((node->__rb_parent_color & 1), color_bit(Color::Red));
                rewrite(color_bit(Color::Red), 0); close();
            }
            have node->__rb_parent_color == address(p) by {
                rewrite(node->__rb_parent_color, address(p) + (node->__rb_parent_color & 1));
                rewrite((node->__rb_parent_color & 1), 0); close();
            }
            have g->rb_left == p by close();
            have ((g->rb_left->__rb_parent_color & ~3) as (struct rb_node*)) == g by close();
            have p->__rb_parent_color == g->rb_left->__rb_parent_color by {
                rewrite(p, g->rb_left); close();
            }
            have ((p->__rb_parent_color & ~3) as (struct rb_node*)) == g by {
                rewrite(p->__rb_parent_color, g->rb_left->__rb_parent_color); close();
            }
            let parent_word = fold(sized_rotation_entry_word(p), {
                up: g, word: p->__rb_parent_color, color: Color::Red
            });
            let grand_word = fold(sized_rotation_entry_word(g), {
                up: 0u64 as (struct rb_node*), word: g->__rb_parent_color, color: Color::Black
            });
            step(); step(); step(); step();
            unfold(parent_word);
            unfold(grand_word);
            unfold(n_left); unfold(n_right);
            have g->rb_left->rb_right == node by close();
            have g->rb_left->rb_right->rb_left == 0 by close();
            have g->rb_left->rb_right->rb_right == 0 by close();
            have node->rb_left == 0 by { rewrite(node, g->rb_left->rb_right); close(); }
            have node->rb_right == 0 by { rewrite(node, g->rb_left->rb_right); close(); }
            let n_left = fold(sized_at(0), { model: SizedTree::Empty });
            let n_right = fold(sized_at(0), { model: SizedTree::Empty });
            let focus = fold(sized_at(node), { model: SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), metadata: n_size, left: n_left, right: n_right });
            have p->rb_right == node by { close(); }
            unfold(p_left);
            have p->rb_left == 0 by close();
            have p->rb_left != p by { rewrite(p->rb_left, 0); close(); }
            let p_left = fold(sized_at(0), { model: SizedTree::Empty });
            have p->rb_right != p by {
                close();
            }
            have g->rb_left == p by close();
            have g->rb_left->__rb_parent_color == address(g) + (g->rb_left->__rb_parent_color & 1) by close();
            have p->__rb_parent_color == address(g) + (p->__rb_parent_color & 1) by {
                rewrite(p, g->rb_left); close();
            }
            have separate(memory(p->__rb_parent_color), memory(g->__rb_parent_color)) by close();
            have p != g by close();
            have g->rb_left != g by { rewrite(g->rb_left, p); close(); }
            let parent_tree = fold(sized_at(p), { model: SizedTree::Node(p, g, Color::Red, 2, SizedTree::Empty, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)), metadata: p_size, left: p_left, right: focus });
            unfold(g_right);
            have g->rb_right == 0 by close();
            have g->rb_right != g by { rewrite(g->rb_right, 0); close(); }
            let g_right = fold(sized_at(0), { model: SizedTree::Empty });
            reveal(color_bit(Color::Black));
            have g->__rb_parent_color == 1 by {
                rewrite(g->__rb_parent_color, address(0u64 as (struct rb_node*)) + (g->__rb_parent_color & 1));
                rewrite((g->__rb_parent_color & 1), color_bit(Color::Black));
                rewrite(color_bit(Color::Black), 1); close();
            }
            have ((g->__rb_parent_color & ~3) as (struct rb_node *)) == 0 by {
                rewrite(g->__rb_parent_color, 1); close();
            }
            have sized_parent_is(SizedTree::Node(p, g, Color::Red, 2, SizedTree::Empty, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)), g) == 1 by {
                reveal(sized_parent_is(SizedTree::Node(p, g, Color::Red, 2, SizedTree::Empty, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)), g));
                rewrite(sized_parent_is(SizedTree::Node(p, g, Color::Red, 2, SizedTree::Empty, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)), g), ((if g == g { 1 } else { 0 }) as int32)); close();
            }
            reveal(sized_value(SizedTree::Node(p, g, Color::Red, 2, SizedTree::Empty, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))));
            reveal(sized_value(SizedTree::Empty));
            have to_integer(3) == 1 + to_integer(sized_value(SizedTree::Node(p, g, Color::Red, 2, SizedTree::Empty, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)))) + to_integer(sized_value(SizedTree::Empty)) by {
                rewrite(sized_value(SizedTree::Node(p, g, Color::Red, 2, SizedTree::Empty, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))), 2);
                rewrite(sized_value(SizedTree::Empty), 0); close();
            }
            let tree = fold(sized_at(g), { model: old(state.model), metadata: g_size, left: parent_tree, right: g_right });
            let state = fold(sized_insert_double_at(node, root), { phase: SizedInsertDoublePhase::Before(g, p), model: old(state.model), tree: tree });
            step(); // Declare tmp before entering the loop.
            loop {
                owns state: sized_insert_double_at(node, root);
                decreases 0;
                invariant node == old(node);
                invariant parent == p;
                invariant g == old(root->rb_node);
                invariant p == old(g->rb_left);
                invariant state.phase == SizedInsertDoublePhase::Before(g, p);
                invariant old(state.phase) == SizedInsertDoublePhase::Before(g, p);
                invariant state.model == sized_double_before(g, p, node);
                initialize by close();
                maintain by {
                    let { tree: loop_tree } = unfold(state);
                    reveal(sized_double_before(g, p, node));
                    have loop_tree.model == SizedTree::Node(g, 0, Color::Black, 3,
                        SizedTree::Node(p, g, Color::Red, 2,
                            SizedTree::Empty, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty) by {
                        rewrite(loop_tree.model, sized_double_before(g, p, node));
                        reveal(sized_double_before(g, p, node));
                        rewrite(sized_double_before(g, p, node), SizedTree::Node(g, 0, Color::Black(), 3, SizedTree::Node(p, g, Color::Red(), 2, SizedTree::Empty(), SizedTree::Node(node, p, Color::Red(), 1, SizedTree::Empty(), SizedTree::Empty())), SizedTree::Empty())); close();
                    }
                    let { metadata: g_size, left: parent_tree, right: g_right } = unfold(loop_tree);
                    let { metadata: p_size, left: p_left, right: focus } = unfold(parent_tree);
                    unfold(g_right); unfold(p_left);
                    let { metadata: n_size, left: n_left, right: n_right } = unfold(focus);
                    let focus = fold(sized_at(node), { model: SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), metadata: n_size, left: n_left, right: n_right });
                    reveal(color_bit(Color::Red)); reveal(color_bit(Color::Black));
                    have p->__rb_parent_color == address(g) by {
                        rewrite(p->__rb_parent_color, address(g) + (p->__rb_parent_color & 1));
                        rewrite((p->__rb_parent_color & 1), color_bit(Color::Red));
                        rewrite(color_bit(Color::Red), 0); close();
                    }
                    have g->__rb_parent_color == 1 by {
                        rewrite(g->__rb_parent_color, address(0) + (g->__rb_parent_color & 1));
                        rewrite((g->__rb_parent_color & 1), color_bit(Color::Black));
                        rewrite(color_bit(Color::Black), 1); close();
                    }
                    have ((g->__rb_parent_color & ~3) as (struct rb_node *)) == 0 by {
                        rewrite(g->__rb_parent_color, 1); close();
                    }
                    let root_tag = fold(sized_root_rotation_parent_word(g, 0), { bits: 1u64 });
                    have g->rb_right == 0 by close();
                    let uncle_link = fold(sized_rotation_saved_link(&g->rb_right), { child: 0u64 as (struct rb_node*) });
                    step(); step(); step(); step(); step(); step();
                    have gparent == g by close();
                    step();
                    have gparent == g by { close(); }
                    have parent == p by { close(); }
                    step(); step(); step();
                    have parent->rb_right == node by { rewrite(parent, p); close(); }
                    step(); // Load the inner-rotation pivot into tmp.
                    have tmp == node by { close(); }
                    step();
                    let { metadata: n_size, left: n_left, right: n_right } = unfold(focus);
                    unfold(n_left); unfold(n_right);
                    have node->rb_right == 0 by { close(); }
                    have gparent->rb_left == parent by { close(); }
                    have separate(memory(node->rb_right), memory(parent->rb_right));
                    have separate(memory(node->rb_right), memory(node->rb_left));
                    have separate(memory(node->rb_right), memory(parent->__rb_parent_color));
                    have separate(memory(node->__rb_parent_color), memory(parent->rb_right));
                    have separate(memory(node->__rb_parent_color), memory(node->rb_left));
                    have separate(memory(node->__rb_parent_color), memory(parent->__rb_parent_color));
                    have parent->rb_left == 0 by { rewrite(parent, p); close(); }
                    let saved_left = fold(sized_rotation_saved_link(&parent->rb_left), { child: 0u64 as (struct rb_node*) });
                    let parent_word = fold(sized_rotation_entry_word(p), {
                        up: g, word: p->__rb_parent_color, color: Color::Red
                    });
                    let node_tag = fold(sized_rotation_entry_word(node), {
                        up: p, word: node->__rb_parent_color, color: Color::Red
                    });
                    let node_right = fold(sized_rotation_saved_link(&node->rb_right), { child: 0u64 as (struct rb_node*) });
                    step(); step();
                    have parent->rb_right == 0 by close();
                    let saved_right = fold(sized_rotation_saved_link(&parent->rb_right), { child: 0u64 as (struct rb_node*) });
                    step();
                    have node->rb_left == parent by { close(); }
                    have separate(memory(node->rb_left), memory(parent->__rb_parent_color));
                    let node_left = fold(sized_rotation_saved_link(&node->rb_left), { child: parent });

                    step_until(call(rb_set_parent_color, 5).entry);
                    unfold(saved_left);
                    unfold(saved_right);
                    unfold(parent_word);
                    have p->rb_left == 0 by { rewrite(p, parent); close(); }
                    have p->rb_right == 0 by { rewrite(p, parent); close(); }
                    let p_left = fold(sized_at(0), { model: SizedTree::Empty });
                    let p_right = fold(sized_at(0), { model: SizedTree::Empty });
                    let before_parent_update = fold(sized_recompute_at(p), {
                        model: SizedTree::Node(p, g, Color::Red, 2, SizedTree::Empty, SizedTree::Empty),
                        metadata: p_size, left: p_left, right: p_right
                    });
                    reveal(sized_root_color_bit(SizedTree::Node(p, g, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)));
                    have 0 == sized_root_color_bit(before_parent_update.model) by close();
                    let { after: demoted } = step(insert::rb_set_parent_color, { tree: before_parent_update });
                    reveal(sized_reparent(SizedTree::Node(p, g, Color::Red, 2, SizedTree::Empty, SizedTree::Empty), node));
                    have demoted.model == SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty) by close();
                    unfold(node_tag);
                    unfold(node_right);
                    unfold(node_left);
                    have node->rb_right == 0 by close();
                    have node->rb_left == p by { rewrite(p, parent); close(); }
                    let other = fold(sized_at(0), { model: SizedTree::Empty });
                    have sized_parent_is(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty), node) == 1 by { reveal(sized_parent_is(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty), node)); rewrite(sized_parent_is(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty), node), ((if node == node { 1 } else { 0 }) as int32)); close(); }
                    have sized_parent_is(SizedTree::Empty, node) == 1 by { reveal(sized_parent_is(SizedTree::Empty, node)); rewrite(sized_parent_is(SizedTree::Empty, node), (1 as int32)); close(); }
                    reveal(sized_value(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)));
                    reveal(sized_left(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)));
                    reveal(sized_right(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)));
                    reveal(sized_value(SizedTree::Empty));
                    have to_integer(sized_value(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty))) == 2 + to_integer(sized_value(sized_left(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)))) + to_integer(sized_value(sized_right(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)))) + to_integer(sized_value(SizedTree::Empty)) by {
                        rewrite(sized_left(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_right(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)), 2);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    let rotated = fold(sized_rotation_left_at(p, node), { model: SizedTree::Node(node, p, Color::Red, 1, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty), metadata: n_size, demoted: demoted, other: other });
                    reveal(sized_left(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)));
                    have 0 <= sized_value(sized_left(sized_left(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)))) by { rewrite(sized_left(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)), SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)); rewrite(sized_left(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty); rewrite(sized_value(SizedTree::Empty), 0); close(); }
                    have 0 <= sized_value(sized_right(sized_left(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)))) by { rewrite(sized_left(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)), SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)); rewrite(sized_right(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty); rewrite(sized_value(SizedTree::Empty), 0); close(); }
                    have sized_value(sized_right(sized_left(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)))) <= 2147483646 by { rewrite(sized_left(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)), SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)); rewrite(sized_right(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty); rewrite(sized_value(SizedTree::Empty), 0); close(); }
                    have sized_value(sized_left(sized_left(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)))) <= 2147483646 - sized_value(sized_right(sized_left(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)))) by { rewrite(sized_left(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)), SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)); rewrite(sized_left(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty); rewrite(sized_right(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty); rewrite(sized_value(SizedTree::Empty), 0); close(); }
                    let { checked: first } = step(RotateTreeLeft, { tree: rotated });
                    let { checked: first } = certify_size(node, { tree: first });
                    have sized_counts_valid(SizedTree::Node(node, p, Color::Red, 2, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)) == 1 by {
                        reveal(sized_counts_valid(SizedTree::Node(node, p, Color::Red, 2, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)));
                        rewrite(sized_counts_valid(SizedTree::Node(node, p, Color::Red, 2, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)), ((if to_integer(2) == (1 + to_integer(sized_value(SizedTree::Node(p, node, Color::Red(), 1, SizedTree::Empty(), SizedTree::Empty()))) + to_integer(sized_value(SizedTree::Empty()))) { (if sized_counts_valid(SizedTree::Node(p, node, Color::Red(), 1, SizedTree::Empty(), SizedTree::Empty())) == 1 { (if sized_counts_valid(SizedTree::Empty()) == 1 { 1 } else { 0 }) } else { 0 }) } else { 0 }) as int32));
                        reveal(sized_counts_valid(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)));
                        rewrite(sized_counts_valid(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)), ((if to_integer(1) == (1 + to_integer(sized_value(SizedTree::Empty())) + to_integer(sized_value(SizedTree::Empty()))) { (if sized_counts_valid(SizedTree::Empty()) == 1 { (if sized_counts_valid(SizedTree::Empty()) == 1 { 1 } else { 0 }) } else { 0 }) } else { 0 }) as int32));
                        reveal(sized_counts_valid(SizedTree::Empty));
                        rewrite(sized_counts_valid(SizedTree::Empty), (1 as int32));
                        reveal(sized_value(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)));
                        rewrite(sized_value(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)), (1 as int32));
                        reveal(sized_value(SizedTree::Empty));
                        rewrite(sized_value(SizedTree::Empty), (0 as int32)); close();
                    }
                    have sized_shape(first.model) == sized_shape(SizedTree::Node(node, p, Color::Red, 2, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)) by {
                        rewrite(sized_shape(first.model), sized_shape(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)));
                        reveal(sized_shape(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)));
                        rewrite(sized_shape(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)), RbTree::Node(node, p, Color::Red(), sized_shape(SizedTree::Node(p, node, Color::Red(), 2, SizedTree::Empty(), SizedTree::Empty())), sized_shape(SizedTree::Empty())));
                        reveal(sized_shape(SizedTree::Node(node, p, Color::Red, 2, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)));
                        rewrite(sized_shape(SizedTree::Node(node, p, Color::Red, 2, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)), RbTree::Node(node, p, Color::Red(), sized_shape(SizedTree::Node(p, node, Color::Red(), 1, SizedTree::Empty(), SizedTree::Empty())), sized_shape(SizedTree::Empty())));
                        reveal(sized_shape(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)));
                        rewrite(sized_shape(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)), RbTree::Node(p, node, Color::Red(), sized_shape(SizedTree::Empty()), sized_shape(SizedTree::Empty())));
                        reveal(sized_shape(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)));
                        rewrite(sized_shape(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)), RbTree::Node(p, node, Color::Red(), sized_shape(SizedTree::Empty()), sized_shape(SizedTree::Empty()))); close();
                    }
                    apply(sized_model_unique(first.model, SizedTree::Node(node, p, Color::Red, 2, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)));
                    have first.model == SizedTree::Node(node, p, Color::Red, 2, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty) by { close(); }
                    let { metadata: n_size, left: p_leaf, right: outer_empty } = unfold(first);
                    unfold(outer_empty);
                    have separate(memory(node->rb_left), memory(gparent->rb_left));
                    have separate(memory(node->rb_left), memory(node->rb_right));
                    have separate(memory(node->rb_left), memory(gparent->__rb_parent_color)) by {
                        have gparent == g by close();
                        have separate(memory(node->rb_left), memory(g->__rb_parent_color)) by close();
                        rewrite(gparent, g);
                        close();
                    }
                    have separate(memory(node->rb_left), memory(node->__rb_parent_color));
                    have separate(memory(node->rb_left), memory(root->rb_node));
                    let { metadata: p_size, left: p_empty_left, right: p_empty_right } = unfold(p_leaf);
                    have node->rb_left == p by close();
                    let p_leaf = fold(sized_at(p), {
                        model: SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty),
                        metadata: p_size, left: p_empty_left, right: p_empty_right
                    });
                    let pivot_left = fold(sized_rotation_saved_link(&node->rb_left), { child: p });
                    step(); step(); step();
                    have gparent->rb_left == 0 by close();
                    let grand_left = fold(sized_rotation_saved_link(&gparent->rb_left), { child: 0u64 as (struct rb_node*) });
                    step();
                    have parent->rb_right == gparent by close();
                    let pivot_right = fold(sized_rotation_saved_link(&parent->rb_right), { child: gparent });
                    step(); step();
                    unfold(root_tag);
                    have gparent == g by close();
                    have gparent->__rb_parent_color == 1 by close();
                    step(insert::__rb_rotate_set_parents, {});
                    unfold(grand_left);
                    have g->rb_left == 0 by { close(); }
                    let g_left = fold(sized_at(0), { model: SizedTree::Empty });
                    unfold(uncle_link);
                    have g->rb_right == 0 by { close(); }
                    let g_right = fold(sized_at(0), { model: SizedTree::Empty });
                    have gparent->__rb_parent_color == address(node) by {
                        rewrite(node, parent); close();
                    }
                    have (gparent->__rb_parent_color & 1) == 0 by {
                        rewrite(gparent->__rb_parent_color, address(node));
                        deduce(aligned(node, 8));
                    }
                    have gparent->__rb_parent_color == address(node) + (gparent->__rb_parent_color & 1) by {
                        rewrite(gparent->__rb_parent_color, address(node));
                        rewrite((address(node) & 1), 0); close();
                    }
                    have separate(memory(gparent->__rb_parent_color), memory(parent->__rb_parent_color)) by close();
                    have gparent != parent by close();
                    let demoted = fold(sized_recompute_at(g), {
                        model: SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty),
                        metadata: g_size, left: g_left, right: g_right
                    });
                    unfold(pivot_left);
                    unfold(pivot_right);
                    have node->rb_right == g by {
                        rewrite(node, parent);
                        rewrite(g, gparent);
                        close();
                    }
                    have node->rb_right != node by {
                        rewrite(node->rb_right, g);
                        rewrite(g, gparent);
                        rewrite(node, parent); close();
                    }
                    have parent == node by { close(); }
                    have parent->__rb_parent_color == 1 by close();
                    have node->__rb_parent_color == 1 by { rewrite(node, parent); close(); }
                    have ((node->__rb_parent_color & ~3) as (struct rb_node *)) == 0 by {
                        rewrite(node->__rb_parent_color, 1); close();
                    }
                    have node->__rb_parent_color == (node->__rb_parent_color & 1) by {
                        rewrite(node->__rb_parent_color, 1); close();
                    }
                    have (node->__rb_parent_color & 1) == color_bit(Color::Black) by {
                        rewrite(node->__rb_parent_color, 1);
                        rewrite(color_bit(Color::Black), 1); close();
                    }
                    have sized_parent_is(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), node) == 1 by {
                        reveal(sized_parent_is(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), node));
                        rewrite(sized_parent_is(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), node), ((if node == node { 1 } else { 0 }) as int32)); close();
                    }
                    have sized_parent_is(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), node) == 1 by {
                        reveal(sized_parent_is(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), node));
                        rewrite(sized_parent_is(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), node), ((if node == node { 1 } else { 0 }) as int32)); close();
                    }
                    have to_integer(sized_value(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty))) == 2 + to_integer(sized_value(sized_left(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)))) + to_integer(sized_value(sized_right(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)))) + to_integer(sized_value(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))) by {
                        reveal(sized_value(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)));
                        rewrite(sized_value(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)), (3 as int32));
                        reveal(sized_left(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)));
                        rewrite(sized_left(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty());
                        reveal(sized_right(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)));
                        rewrite(sized_right(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty());
                        reveal(sized_value(SizedTree::Empty));
                        rewrite(sized_value(SizedTree::Empty), (0 as int32));
                        reveal(sized_value(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)));
                        rewrite(sized_value(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)), (1 as int32)); close();
                    }
                    let second_rotated = fold(sized_rotation_right_at(g, node), {
                        model: SizedTree::Node(node, 0, Color::Black, 2,
                            SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty),
                            SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)),
                        metadata: n_size, other: p_leaf, demoted: demoted
                    });
                    reveal(sized_right(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty))));
                    reveal(sized_left(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)));
                    reveal(sized_right(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)));
                    reveal(sized_value(SizedTree::Empty));
                    have 0 <= sized_value(sized_left(sized_right(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty))))) by {
                        rewrite(sized_right(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty))), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty));
                        rewrite(sized_left(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    have 0 <= sized_value(sized_right(sized_right(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty))))) by {
                        rewrite(sized_right(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty))), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty));
                        rewrite(sized_right(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    have sized_value(sized_right(sized_right(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty))))) <= 2147483646 by {
                        rewrite(sized_right(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty))), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty));
                        rewrite(sized_right(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    have sized_value(sized_left(sized_right(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty))))) <= 2147483646 - sized_value(sized_right(sized_right(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty))))) by {
                        rewrite(sized_right(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty))), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty));
                        rewrite(sized_left(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_right(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    let kept_root = fold(sized_rotation_saved_link(&root->rb_node), { child: node });
                    let { checked: second } = step(RotateTreeRight, { tree: second_rotated });
                    unfold(kept_root);
                    have sized_shape(second.model) == sized_double_after(g, p, node) by {
                        rewrite(sized_shape(second.model), sized_shape(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty))));
                        reveal(sized_shape(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty))));
                        rewrite(sized_shape(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty))), RbTree::Node(node, 0, Color::Black(), sized_shape(SizedTree::Node(p, node, Color::Red(), 1, SizedTree::Empty(), SizedTree::Empty())), sized_shape(SizedTree::Node(g, node, Color::Red(), 3, SizedTree::Empty(), SizedTree::Empty()))));
                        reveal(sized_shape(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)));
                        rewrite(sized_shape(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)), RbTree::Node(p, node, Color::Red(), sized_shape(SizedTree::Empty()), sized_shape(SizedTree::Empty())));
                        reveal(sized_shape(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)));
                        rewrite(sized_shape(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)), RbTree::Node(g, node, Color::Red(), sized_shape(SizedTree::Empty()), sized_shape(SizedTree::Empty())));
                        reveal(sized_shape(SizedTree::Empty));
                        rewrite(sized_shape(SizedTree::Empty), RbTree::Empty());
                        reveal(sized_double_after(g, p, node));
                        rewrite(sized_double_after(g, p, node), RbTree::Node(node, 0, Color::Black(), RbTree::Node(p, node, Color::Red(), RbTree::Empty(), RbTree::Empty()), RbTree::Node(g, node, Color::Red(), RbTree::Empty(), RbTree::Empty()))); close();
                    }
                    let state = fold(sized_insert_double_at(node, root), {
                        phase: SizedInsertDoublePhase::After(g, p), model: second.model,
                        tree: second
                    });
                    have state.phase == sized_double_finish(old(state.phase)) by {
                        reveal(sized_double_finish(SizedInsertDoublePhase::Before(g, p))); close();
                    }
                    have sized_shape(state.model) == sized_double_expected(old(state.phase), node) by {
                        rewrite(old(state.phase), SizedInsertDoublePhase::Before(g, p));
                        reveal(sized_double_expected(SizedInsertDoublePhase::Before(g, p), node));
                        rewrite(sized_double_expected(SizedInsertDoublePhase::Before(g, p), node), sized_double_after(g, p, node)); close();
                    }
                    step();


                }
            }
            have node == old(node) by { close(); }
            step_until(function.exit);
        },
    }
}

void insert::__rb_insert_augmented(struct rb_node* node, struct rb_root* root,
                  void (*augment_rotate)(struct rb_node*, struct rb_node*)) {
    requires RotateTreeRight(augment_rotate);
    requires RotateTreeLeft(augment_rotate);
    owns state: sized_insert_double_at(node, root);
    requires sized_double_pending(state.phase) == 1;
    ensures state.phase == sized_double_finish(old(state.phase));
    ensures sized_shape(state.model) == sized_double_expected(old(state.phase), node);
} by {
    step(insert::__rb_insert, { state: state });
}

void insert::rb_insert_augmented(struct rb_node* node, struct rb_root* root,
                         const struct rb_augment_callbacks* augment) {
    views augment->rotate;
    requires RotateTreeRight(augment->rotate);
    requires RotateTreeLeft(augment->rotate);
    owns state: sized_insert_double_at(node, root);
    requires sized_double_pending(state.phase) == 1;
    ensures state.phase == sized_double_finish(old(state.phase));
    ensures sized_shape(state.model) == sized_double_expected(old(state.phase), node);
} by {
    have separate(state, memory(augment->rotate)) by close();
    step(insert::__rb_insert_augmented, { state: state });
}
