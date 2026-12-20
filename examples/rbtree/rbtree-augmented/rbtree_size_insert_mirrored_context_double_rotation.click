// Two writable insertion callbacks under an owned ancestor context.
verifying "rb_insert_augmented.c" as insert;
verifying "rbtree_size_rotate.c";
verifying "rbtree_size_copy.c";
verifying "rbtree_size_compute.c";
import "rbtree_size_rotate_model.click";
import "rbtree_size_model_unique.click";
import "rbtree_size_rotate_set_parents.click";

spec enum SizedInsertMirroredContextDoublePhase {
    Before(struct rb_node*, struct rb_node*, struct rb_node*),
    After(struct rb_node*, struct rb_node*, struct rb_node*),
}

function sized_mirrored_context_double_pending(phase: SizedInsertMirroredContextDoublePhase) -> int32 {
    match phase {
        SizedInsertMirroredContextDoublePhase::Before(g, p, above) => 1,
        SizedInsertMirroredContextDoublePhase::After(g, p, above) => 0,
    }
}

function sized_mirrored_context_double_finish(phase: SizedInsertMirroredContextDoublePhase) -> SizedInsertMirroredContextDoublePhase {
    match phase {
        SizedInsertMirroredContextDoublePhase::Before(g, p, above) => SizedInsertMirroredContextDoublePhase::After(g, p, above),
        SizedInsertMirroredContextDoublePhase::After(g, p, above) => SizedInsertMirroredContextDoublePhase::After(g, p, above),
    }
}

function sized_mirrored_context_double_before(g: struct rb_node*, p: struct rb_node*, n: struct rb_node*, above: struct rb_node*) -> SizedTree {
    SizedTree::Node(g, above, Color::Black, 3, SizedTree::Empty, SizedTree::Node(p, g, Color::Red, 2, SizedTree::Node(n, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty))
}

function sized_mirrored_context_double_after(g: struct rb_node*, p: struct rb_node*, n: struct rb_node*, above: struct rb_node*) -> RbTree {
    RbTree::Node(n, above, Color::Black, RbTree::Node(g, n, Color::Red, RbTree::Empty, RbTree::Empty), RbTree::Node(p, n, Color::Red, RbTree::Empty, RbTree::Empty))
}

function sized_mirrored_context_double_expected(phase: SizedInsertMirroredContextDoublePhase, node: struct rb_node*) -> RbTree {
    match phase {
        SizedInsertMirroredContextDoublePhase::Before(g, p, above) => sized_mirrored_context_double_after(g, p, node, above),
        SizedInsertMirroredContextDoublePhase::After(g, p, above) => sized_mirrored_context_double_after(g, p, node, above),
    }
}

resource sized_insert_mirrored_context_double_at(node: struct rb_node*, root: struct rb_root*) {
    field phase: SizedInsertMirroredContextDoublePhase;
    field model: SizedTree;
    field context: SizedContext;
    field whole_model: SizedTree;
    match phase {
        SizedInsertMirroredContextDoublePhase::Before(g, p, above) => {
            owns link: sized_link_at(g, root, 3);
            owns tree: sized_at(g);
            fact link.model == context;
            fact above == sized_context_parent(context, 0);
            fact tree.model == model;
            fact model == sized_mirrored_context_double_before(g, p, node, above);
        },
        SizedInsertMirroredContextDoublePhase::After(g, p, above) => {
            owns root->rb_node;
            owns whole: sized_at(root->rb_node);
            fact above == sized_context_parent(context, 0);
            fact whole.model == whole_model;
            fact sized_parent_is(whole.model, 0) == 1;
        },
    }
}

// Retain complete node observations through read-only C steps.
resource mirrored_context_double_node_frame(p: struct rb_node*, up: struct rb_node*) {
    field color: Color;
    field word: uint64;
    field right: struct rb_node*;
    field left: struct rb_node*;
    owns p->__rb_parent_color;
    fact p->__rb_parent_color == word;
    fact p->__rb_parent_color == address(up) + (p->__rb_parent_color & 1);
    fact ((p->__rb_parent_color & ~3) as (struct rb_node*)) == up;
    fact (p->__rb_parent_color & 1) == color_bit(color);
    owns p->rb_right;
    owns p->rb_left;
    fact p->rb_right == right;
    fact p->rb_left == left;
    fact p->rb_right != p;
    fact p->rb_left != p;
}

resource mirrored_context_double_tag(p: struct rb_node*, up: struct rb_node*) {
    field color: Color;
    field word: uint64;
    owns p->__rb_parent_color;
    fact p->__rb_parent_color == word;
    fact p->__rb_parent_color == address(up) + (p->__rb_parent_color & 1);
    fact ((p->__rb_parent_color & ~3) as (struct rb_node*)) == up;
    fact (p->__rb_parent_color & 1) == color_bit(color);
}

resource mirrored_context_double_link(slot: struct rb_node**) {
    field child: struct rb_node*;
    owns *slot;
    fact *slot == child;
}

void insert::__rb_insert(struct rb_node* node, struct rb_root* root,
                  void (*augment_rotate)(struct rb_node*, struct rb_node*)) {
    requires RotateTreeLeft(augment_rotate);
    requires RotateTreeRight(augment_rotate);
    owns state: sized_insert_mirrored_context_double_at(node, root);
    requires sized_mirrored_context_double_pending(state.phase) == 1;
    ensures state.context == old(state.context);
    ensures state.whole_model == sized_plug(old(state.context), state.model);
    ensures state.phase == sized_mirrored_context_double_finish(old(state.phase));
    ensures sized_shape(state.model) == sized_mirrored_context_double_expected(old(state.phase), node);
} by {
    match state.phase {
        SizedInsertMirroredContextDoublePhase::After(g, p, above) => {
            have sized_mirrored_context_double_pending(state.phase) != 1 by {
                rewrite(state.phase, SizedInsertMirroredContextDoublePhase::After(g, p, above));
                reveal(sized_mirrored_context_double_pending(SizedInsertMirroredContextDoublePhase::After(g, p, above))); close();
            }
            close();
        },
        SizedInsertMirroredContextDoublePhase::Before(g, p, above) => {
            let { tree: tree, link: link } = unfold(state);
            reveal(sized_mirrored_context_double_before(g, p, node, above));
            have tree.model == SizedTree::Node(g, above, Color::Black, 3, SizedTree::Empty,
                SizedTree::Node(p, g, Color::Red, 2, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty),
                    SizedTree::Empty)) by {
                rewrite(tree.model, sized_mirrored_context_double_before(g, p, node, above));
                reveal(sized_mirrored_context_double_before(g, p, node, above)); close();
            }
            let { metadata: g_size, right: parent_tree, left: g_left } = unfold(tree);
            let { metadata: p_size, right: p_right, left: focus } = unfold(parent_tree);
            let { metadata: n_size, right: n_right, left: n_left } = unfold(focus);
            reveal(color_bit(Color::Red));
            have (node->__rb_parent_color & 1) == 0 by {
                rewrite((node->__rb_parent_color & 1), color_bit(Color::Red));
                rewrite(color_bit(Color::Red), 0); close();
            }
            have node->__rb_parent_color == address(p) by {
                rewrite(node->__rb_parent_color, address(p) + (node->__rb_parent_color & 1));
                rewrite((node->__rb_parent_color & 1), 0); close();
            }
            have p == g->rb_right by close();
            have p->__rb_parent_color == address(g) + (p->__rb_parent_color & 1) by {
                rewrite(p, g->rb_right);
                close();
            }
            have ((p->__rb_parent_color & ~3) as (struct rb_node *)) == g by {
                rewrite(p, g->rb_right);
                close();
            }
            have (p->__rb_parent_color & 1) == color_bit(Color::Red) by {
                rewrite(p, g->rb_right);
                close();
            }
            let initial_parent = fold(mirrored_context_double_node_frame(p, g), { color: Color::Red, word: p->__rb_parent_color, right: p->rb_right, left: p->rb_left });
            let initial_grandparent = fold(mirrored_context_double_node_frame(g, above), { color: Color::Black, word: g->__rb_parent_color, right: g->rb_right, left: g->rb_left });
            have node == g->rb_right->rb_left by close();
            unfold(n_left); unfold(n_right);
            have node->rb_left == 0 by {
                rewrite(node, g->rb_right->rb_left);
                close();
            }
            have node->rb_right == 0 by {
                rewrite(node, g->rb_right->rb_left);
                close();
            }
            step(); step(); step(); step();
            unfold(initial_grandparent);
            unfold(initial_parent);
            let n_right = fold(sized_at(0), { model: SizedTree::Empty });
            let n_left = fold(sized_at(0), { model: SizedTree::Empty });
            let focus = fold(sized_at(node), { model: SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), metadata: n_size, right: n_right, left: n_left });
            have p->rb_left == node by { close(); }
            have p->rb_right != p by {
                close();
            }
            have p->rb_left != p by {
                close();
            }
            let parent_tree = fold(sized_at(p), { model: SizedTree::Node(p, g, Color::Red, 2, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty), metadata: p_size, right: p_right, left: focus });
            have ((g->__rb_parent_color & ~3) as (struct rb_node*)) == above by close();
            let tree = fold(sized_at(g), { model: SizedTree::Node(g, above, Color::Black, 3, SizedTree::Empty, SizedTree::Node(p, g, Color::Red, 2, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)), metadata: g_size, right: parent_tree, left: g_left });
            have tree.model == old(state.model) by close();
            let state = fold(sized_insert_mirrored_context_double_at(node, root), { phase: SizedInsertMirroredContextDoublePhase::Before(g, p, above), model: old(state.model), context: old(state.context), whole_model: old(state.whole_model), tree: tree, link: link });
            step(); // Declare tmp before entering the C loop.
            loop {
                owns state: sized_insert_mirrored_context_double_at(node, root);
                decreases 0;
                invariant node == old(node);
                invariant parent == p;
                invariant state.context == old(state.context);
                invariant p == old(g->rb_right);
                invariant state.phase == SizedInsertMirroredContextDoublePhase::Before(g, p, above);
                invariant old(state.phase) == SizedInsertMirroredContextDoublePhase::Before(g, p, above);
                invariant state.model == sized_mirrored_context_double_before(g, p, node, above);
                initialize by close();
                maintain by {
                    let { tree: loop_tree, link: link } = unfold(state);
                    reveal(sized_mirrored_context_double_before(g, p, node, above));
                    have loop_tree.model == SizedTree::Node(g, above, Color::Black, 3, SizedTree::Empty,
                        SizedTree::Node(p, g, Color::Red, 2, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty),
                            SizedTree::Empty)) by {
                        rewrite(loop_tree.model, sized_mirrored_context_double_before(g, p, node, above));
                        reveal(sized_mirrored_context_double_before(g, p, node, above)); close();
                    }
                    let { metadata: g_size, right: parent_tree, left: g_left } = unfold(loop_tree);
                    let { metadata: p_size, right: p_right, left: focus } = unfold(parent_tree);
                    unfold(g_left); unfold(p_right);
                    let { metadata: n_size, right: n_right, left: n_left } = unfold(focus);
                    have separate(memory(g->__rb_parent_color), memory(node->__rb_parent_color)) by close();
                    have g != node by close();
                    let focus = fold(sized_at(node), { model: SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), metadata: n_size, right: n_right, left: n_left });
                    reveal(color_bit(Color::Red)); reveal(color_bit(Color::Black));
                    have p->__rb_parent_color == address(g) by {
                        rewrite(p->__rb_parent_color, address(g) + (p->__rb_parent_color & 1));
                        rewrite((p->__rb_parent_color & 1), color_bit(Color::Red));
                        rewrite(color_bit(Color::Red), 0); close();
                    }
                    have g->__rb_parent_color == address(above) + 1 by {
                        rewrite(g->__rb_parent_color, address(above) + (g->__rb_parent_color & 1));
                        rewrite((g->__rb_parent_color & 1), color_bit(Color::Black));
                        rewrite(color_bit(Color::Black), 1); close();
                    }
                    let loop_parent = fold(mirrored_context_double_node_frame(p, g), { color: Color::Red, word: p->__rb_parent_color, right: p->rb_right, left: p->rb_left });
                    let loop_grandparent = fold(mirrored_context_double_node_frame(g, above), { color: Color::Black, word: g->__rb_parent_color, right: g->rb_right, left: g->rb_left });
                    step(); step(); step(); step(); step(); step();
                    have gparent == g by close();
                    step();
                    unfold(loop_grandparent);
                    have gparent == g by close();
                    have parent == p by close();
                    let grandparent_tag = fold(mirrored_context_double_tag(g, above), { color: Color::Black, word: g->__rb_parent_color });
                    let grandparent_right = fold(mirrored_context_double_link(&g->rb_right), { child: g->rb_right });
                    let grandparent_left = fold(mirrored_context_double_link(&g->rb_left), { child: g->rb_left });
                    step(); step(); step(); step();
                    step(); // Load parent->rb_left into tmp after skipping the uncle case.
                    unfold(loop_parent);
                    have p->rb_left == node by close();
                    have tmp == node by close();
                    step();
                    let { metadata: n_size, right: n_right, left: n_left } = unfold(focus);
                    unfold(n_right); unfold(n_left);
                    have node->rb_right == 0 by close();
                    have node->rb_left == 0 by close();
                    let node_tag = fold(mirrored_context_double_tag(node, p), { color: Color::Red, word: node->__rb_parent_color });
                    let outer_left = fold(mirrored_context_double_link(&node->rb_left), { child: node->rb_left });
                    let parent_right = fold(mirrored_context_double_link(&p->rb_right), { child: p->rb_right });
                    step(); step(); // Read the null middle child and store it in parent->rb_left.
                    have p->rb_left == 0 by close();
                    let parent_left = fold(mirrored_context_double_link(&p->rb_left), { child: p->rb_left });
                    step(); // Put the old parent under the inner pivot.
                    have node->rb_right == p by close();
                    let inner_right = fold(mirrored_context_double_link(&node->rb_right), { child: node->rb_right });
                    step(); step(); step(); // Skip the null child and update the old parent's tag.
                    unfold(parent_right); unfold(parent_left);
                    unfold(inner_right); unfold(outer_left); unfold(node_tag);
                    have p->rb_right == 0 by close();
                    have p->rb_left == 0 by close();
                    let p_right = fold(sized_at(0), { model: SizedTree::Empty });
                    let p_left = fold(sized_at(0), { model: SizedTree::Empty });
                    have p->__rb_parent_color == address(node) by close();
                    have ((p->__rb_parent_color & ~3) as (struct rb_node*)) == node by close();
                    have (p->__rb_parent_color & 1) == 0 by {
                        rewrite(p->__rb_parent_color, address(node)); deduce(aligned(node, 8));
                    }
                    have p->__rb_parent_color == address(node) + (p->__rb_parent_color & 1) by {
                        rewrite((p->__rb_parent_color & 1), 0);
                        rewrite(p->__rb_parent_color, address(node)); close();
                    }
                    let demoted = fold(sized_recompute_at(p), { model: SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty), metadata: p_size, right: p_right, left: p_left });
                    have node->rb_left == 0 by close();
                    let other = fold(sized_at(0), { model: SizedTree::Empty });
                    have sized_parent_is(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty), node) == 1 by { reveal(sized_parent_is(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty), node)); close(); }
                    have sized_parent_is(SizedTree::Empty, node) == 1 by { reveal(sized_parent_is(SizedTree::Empty, node)); close(); }
                    reveal(sized_value(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)));
                    reveal(sized_right(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)));
                    reveal(sized_left(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)));
                    reveal(sized_value(SizedTree::Empty));
                    have to_integer(sized_value(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty))) == 2 + to_integer(sized_value(sized_right(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)))) + to_integer(sized_value(sized_left(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)))) + to_integer(sized_value(SizedTree::Empty)) by {
                        rewrite(sized_right(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_left(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)), 2);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    let rotated = fold(sized_rotation_right_at(p, node), { model: SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)), metadata: n_size, demoted: demoted, other: other });
                    reveal(sized_right(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty))));
                    have 0 <= sized_value(sized_right(sized_right(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty))))) by { rewrite(sized_right(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty))), SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)); rewrite(sized_right(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty); rewrite(sized_value(SizedTree::Empty), 0); close(); }
                    have 0 <= sized_value(sized_left(sized_right(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty))))) by { rewrite(sized_right(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty))), SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)); rewrite(sized_left(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty); rewrite(sized_value(SizedTree::Empty), 0); close(); }
                    have sized_value(sized_left(sized_right(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty))))) <= 2147483646 by { rewrite(sized_right(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty))), SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)); rewrite(sized_left(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty); rewrite(sized_value(SizedTree::Empty), 0); close(); }
                    have sized_value(sized_right(sized_right(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty))))) <= 2147483646 - sized_value(sized_left(sized_right(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty))))) by { rewrite(sized_right(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty))), SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)); rewrite(sized_right(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty); rewrite(sized_left(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty); rewrite(sized_value(SizedTree::Empty), 0); close(); }
                    let { checked: first } = step(RotateTreeRight, { tree: rotated });
                    let { checked: first } = certify_size(node, { tree: first });
                    have sized_counts_valid(SizedTree::Node(node, p, Color::Red, 2, SizedTree::Empty, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))) == 1 by {
                        reveal(sized_counts_valid(SizedTree::Node(node, p, Color::Red, 2, SizedTree::Empty, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))));
                        rewrite(sized_counts_valid(SizedTree::Node(node, p, Color::Red, 2, SizedTree::Empty, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))), ((if to_integer(2) == (1 + to_integer(sized_value(SizedTree::Empty())) + to_integer(sized_value(SizedTree::Node(p, node, Color::Red(), 1, SizedTree::Empty(), SizedTree::Empty())))) { (if sized_counts_valid(SizedTree::Empty()) == 1 { (if sized_counts_valid(SizedTree::Node(p, node, Color::Red(), 1, SizedTree::Empty(), SizedTree::Empty())) == 1 { 1 } else { 0 }) } else { 0 }) } else { 0 }) as int32));
                        reveal(sized_counts_valid(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)));
                        rewrite(sized_counts_valid(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)), ((if to_integer(1) == (1 + to_integer(sized_value(SizedTree::Empty())) + to_integer(sized_value(SizedTree::Empty()))) { (if sized_counts_valid(SizedTree::Empty()) == 1 { (if sized_counts_valid(SizedTree::Empty()) == 1 { 1 } else { 0 }) } else { 0 }) } else { 0 }) as int32));
                        reveal(sized_counts_valid(SizedTree::Empty));
                        rewrite(sized_counts_valid(SizedTree::Empty), (1 as int32));
                        reveal(sized_value(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)));
                        rewrite(sized_value(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)), (1 as int32));
                        reveal(sized_value(SizedTree::Empty));
                        rewrite(sized_value(SizedTree::Empty), (0 as int32)); close();
                    }
                    have sized_shape(first.model) == sized_shape(SizedTree::Node(node, p, Color::Red, 2, SizedTree::Empty, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))) by {
                        rewrite(sized_shape(first.model), sized_shape(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty))));
                        reveal(sized_shape(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty))));
                        reveal(sized_shape(SizedTree::Node(node, p, Color::Red, 2, SizedTree::Empty, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))));
                        reveal(sized_shape(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)));
                        reveal(sized_shape(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))); close();
                    }
                    apply(sized_model_unique(first.model, SizedTree::Node(node, p, Color::Red, 2, SizedTree::Empty, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))));
                    have first.model == SizedTree::Node(node, p, Color::Red, 2, SizedTree::Empty, SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)) by { close(); }
                    let { metadata: n_size, right: p_leaf, left: outer_empty } = unfold(first);
                    unfold(outer_empty);
                    let { metadata: p_size, right: p_empty_right, left: p_empty_left } = unfold(p_leaf);
                    have node->rb_right == p by close();
                    let p_leaf = fold(sized_at(p), { model: SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), metadata: p_size, right: p_empty_right, left: p_empty_left });
                    let kept_right = fold(mirrored_context_double_link(&node->rb_right), { child: p });
                    unfold(grandparent_right);
                    step(); step(); step(); // Select the pivot and store the null outer middle child.
                    have parent == node by close();
                    have g->rb_right == 0 by close();
                    let kept_g_right = fold(mirrored_context_double_link(&g->rb_right), { child: g->rb_right });
                    step(); // Put the grandparent under the promoted pivot.
                    have node->rb_left == g by close();
                    let kept_left = fold(mirrored_context_double_link(&node->rb_left), { child: node->rb_left });
                    step(); step(); // The outer middle child is null.
                    unfold(grandparent_tag);
                    have g->__rb_parent_color == address(above) + 1 by close();
                    unfold(g_size);
                    have sized_context_parent_word(link.model, g->__rb_parent_color) == 1 by {
                        apply(sized_context_parent_word_black(link.model, above, g->__rb_parent_color));
                    }
                    let before_parent_update = statement(1).statement(4).statement(16).entry;
                    have ((g->__rb_parent_color & ~3) as (struct rb_node*)) == above by close();
                    have ((g->__rb_parent_color & ~3) as (struct rb_node*)) == sized_context_parent(link.model, 0) by {
                        rewrite(sized_context_parent(link.model, 0), above); close();
                    }
                    let { after: link } = step(insert::__rb_rotate_set_parents, { c: link });
                    let g_size = fold(size_metadata(g), { value: 3 });
                    unfold(kept_g_right); unfold(grandparent_left);
                    unfold(kept_right); unfold(kept_left);
                    have g->rb_right == 0 by close();
                    have g->rb_left == 0 by close();
                    let g_right = fold(sized_at(0), { model: SizedTree::Empty });
                    let g_left = fold(sized_at(0), { model: SizedTree::Empty });
                    let demoted = fold(sized_recompute_at(g), {
                        model: SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty),
                        metadata: g_size, right: g_right, left: g_left
                    });
                    have node->rb_right == p by close();
                    have node->rb_left == g by close();
                    have parent == node by close();
                    have node->__rb_parent_color == at(before_parent_update, g->__rb_parent_color) by { close(); }
                    have node->__rb_parent_color == address(above) + (node->__rb_parent_color & 1) by {
                        rewrite(node->__rb_parent_color, at(before_parent_update, g->__rb_parent_color));
                        close();
                    }
                    have (node->__rb_parent_color & 1) == color_bit(Color::Black) by {
                        rewrite(node->__rb_parent_color, at(before_parent_update, g->__rb_parent_color));
                        close();
                    }
                    have sized_parent_is(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), node) == 1 by {
                        reveal(sized_parent_is(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), node)); close();
                    }
                    have sized_parent_is(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), node) == 1 by {
                        reveal(sized_parent_is(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), node)); close();
                    }
                    have to_integer(sized_value(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty))) == 2 + to_integer(sized_value(sized_left(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)))) + to_integer(sized_value(sized_right(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)))) + to_integer(sized_value(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))) by {
                        reveal(sized_value(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)));
                        reveal(sized_right(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)));
                        reveal(sized_left(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)));
                        reveal(sized_value(SizedTree::Empty));
                        reveal(sized_value(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))); close();
                    }
                    let second_rotated = fold(sized_rotation_left_at(g, node), {
                        model: SizedTree::Node(node, above, Color::Black, 2,
                            SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty),
                            SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)),
                        metadata: n_size, other: p_leaf, demoted: demoted
                    });
                    reveal(sized_left(SizedTree::Node(node, above, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))));
                    reveal(sized_right(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)));
                    reveal(sized_left(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)));
                    reveal(sized_value(SizedTree::Empty));
                    have 0 <= sized_value(sized_right(sized_left(SizedTree::Node(node, above, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))))) by {
                        rewrite(sized_left(SizedTree::Node(node, above, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty));
                        rewrite(sized_right(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    have 0 <= sized_value(sized_left(sized_left(SizedTree::Node(node, above, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))))) by {
                        rewrite(sized_left(SizedTree::Node(node, above, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty));
                        rewrite(sized_left(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    have sized_value(sized_left(sized_left(SizedTree::Node(node, above, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))))) <= 2147483646 by {
                        rewrite(sized_left(SizedTree::Node(node, above, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty));
                        rewrite(sized_left(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    have sized_value(sized_right(sized_left(SizedTree::Node(node, above, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))))) <= 2147483646 - sized_value(sized_left(sized_left(SizedTree::Node(node, above, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))))) by {
                        rewrite(sized_left(SizedTree::Node(node, above, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty));
                        rewrite(sized_right(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_left(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    let { checked: second } = step(RotateTreeLeft, { tree: second_rotated });
                    have sized_shape(second.model) == sized_mirrored_context_double_after(g, p, node, above) by {
                        rewrite(sized_shape(second.model), sized_shape(SizedTree::Node(node, above, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))));
                        reveal(sized_shape(SizedTree::Node(node, above, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))));
                        reveal(sized_shape(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)));
                        reveal(sized_shape(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)));
                        reveal(sized_shape(SizedTree::Empty));
                        reveal(sized_mirrored_context_double_after(g, p, node, above)); close();
                    }
                    have rb_subtree_size(sized_mirrored_context_double_after(g, p, node, above)) == 3 by {
                        reveal(sized_mirrored_context_double_after(g, p, node, above));
                        rewrite(sized_mirrored_context_double_after(g, p, node, above), RbTree::Node(node, above, Color::Black(), RbTree::Node(g, node, Color::Red(), RbTree::Empty(), RbTree::Empty()), RbTree::Node(p, node, Color::Red(), RbTree::Empty(), RbTree::Empty())));
                        reveal(rb_subtree_size(RbTree::Node(node, above, Color::Black, RbTree::Node(g, node, Color::Red, RbTree::Empty, RbTree::Empty), RbTree::Node(p, node, Color::Red, RbTree::Empty, RbTree::Empty))));
                        rewrite(rb_subtree_size(RbTree::Node(node, above, Color::Black, RbTree::Node(g, node, Color::Red, RbTree::Empty, RbTree::Empty), RbTree::Node(p, node, Color::Red, RbTree::Empty, RbTree::Empty))), ((rb_subtree_size(RbTree::Node(g, node, Color::Red(), RbTree::Empty(), RbTree::Empty())) + rb_subtree_size(RbTree::Node(p, node, Color::Red(), RbTree::Empty(), RbTree::Empty())) + 1) : Integer));
                        reveal(rb_subtree_size(RbTree::Node(p, node, Color::Red, RbTree::Empty, RbTree::Empty)));
                        rewrite(rb_subtree_size(RbTree::Node(p, node, Color::Red, RbTree::Empty, RbTree::Empty)), ((rb_subtree_size(RbTree::Empty()) + rb_subtree_size(RbTree::Empty()) + 1) : Integer));
                        reveal(rb_subtree_size(RbTree::Node(g, node, Color::Red, RbTree::Empty, RbTree::Empty)));
                        rewrite(rb_subtree_size(RbTree::Node(g, node, Color::Red, RbTree::Empty, RbTree::Empty)), ((rb_subtree_size(RbTree::Empty()) + rb_subtree_size(RbTree::Empty()) + 1) : Integer));
                        reveal(rb_subtree_size(RbTree::Empty));
                        rewrite(rb_subtree_size(RbTree::Empty), (0 : Integer)); close();
                    }
                    have to_integer(sized_value(second.model)) == 3 by {
                        rewrite(to_integer(sized_value(second.model)), rb_subtree_size(sized_shape(second.model)));
                        rewrite(sized_shape(second.model), sized_mirrored_context_double_after(g, p, node, above)); close();
                    }
                    have sized_value(second.model) == 3;
                    apply(sized_parent_is_shape(second.model, above));
                    have rb_parent_is(sized_shape(second.model), above) == 1 by {
                        rewrite(sized_shape(second.model), sized_mirrored_context_double_after(g, p, node, above));
                        reveal(sized_mirrored_context_double_after(g, p, node, above));
                        reveal(rb_parent_is(RbTree::Node(node, above, Color::Black, RbTree::Node(g, node, Color::Red, RbTree::Empty, RbTree::Empty), RbTree::Node(p, node, Color::Red, RbTree::Empty, RbTree::Empty)), above)); close();
                    }
                    have sized_parent_is(second.model, above) == 1 by {
                        rewrite(sized_parent_is(second.model, above), rb_parent_is(sized_shape(second.model), above)); close();
                    }
                    let { frames: path } = unfold(link);
                    have path.model == old(state.context) by { close(); }
                    have sized_parent_is(second.model, sized_context_parent(path.model, 0)) == 1 by {
                        rewrite(path.model, old(state.context));
                        rewrite(sized_context_parent(old(state.context), 0), above); close();
                    }
                    let { whole: whole } = restore_sized_context(node, root->rb_node, 0, 3, { path: path, sub: second });
                    have whole.model == sized_plug(old(state.context), at(region(77).entry, second.model)) by { close(); }
                    let state = fold(sized_insert_mirrored_context_double_at(node, root), {
                        phase: SizedInsertMirroredContextDoublePhase::After(g, p, above), model: at(region(77).entry, second.model), context: old(state.context), whole_model: whole.model,
                        whole: whole
                    });
                    have state.context == old(state.context) by { close(); }
                    have state.whole_model == sized_plug(old(state.context), state.model) by { close(); }
                    have state.phase == sized_mirrored_context_double_finish(old(state.phase)) by {
                        reveal(sized_mirrored_context_double_finish(SizedInsertMirroredContextDoublePhase::Before(g, p, above))); close();
                    }
                    have sized_shape(state.model) == sized_mirrored_context_double_expected(old(state.phase), node) by {
                        rewrite(old(state.phase), SizedInsertMirroredContextDoublePhase::Before(g, p, above));
                        reveal(sized_mirrored_context_double_expected(SizedInsertMirroredContextDoublePhase::Before(g, p, above), node)); close();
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
    requires RotateTreeLeft(augment_rotate);
    requires RotateTreeRight(augment_rotate);
    owns state: sized_insert_mirrored_context_double_at(node, root);
    requires sized_mirrored_context_double_pending(state.phase) == 1;
    ensures state.context == old(state.context);
    ensures state.whole_model == sized_plug(old(state.context), state.model);
    ensures state.phase == sized_mirrored_context_double_finish(old(state.phase));
    ensures sized_shape(state.model) == sized_mirrored_context_double_expected(old(state.phase), node);
} by {
    step(insert::__rb_insert, { state: state });
}

void insert::rb_insert_augmented(struct rb_node* node, struct rb_root* root,
                         const struct rb_augment_callbacks* augment) {
    views augment->rotate;
    requires RotateTreeLeft(augment->rotate);
    requires RotateTreeRight(augment->rotate);
    owns state: sized_insert_mirrored_context_double_at(node, root);
    requires sized_mirrored_context_double_pending(state.phase) == 1;
    ensures state.context == old(state.context);
    ensures state.whole_model == sized_plug(old(state.context), state.model);
    ensures state.phase == sized_mirrored_context_double_finish(old(state.phase));
    ensures sized_shape(state.model) == sized_mirrored_context_double_expected(old(state.phase), node);
} by {
    have separate(state, memory(augment->rotate)) by close();
    step(insert::__rb_insert_augmented, { state: state });
}
