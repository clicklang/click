// Two writable insertion callbacks with an arbitrary far subtree and owned context.
verifying "rb_insert_augmented.c" as insert;
verifying "rbtree_size_rotate.c";
verifying "rbtree_size_copy.c";
verifying "rbtree_size_compute.c";
import "rbtree_size_rotate_model.click";
import "rbtree_size_model_unique.click";
import "rbtree_size_insert_double_subtree_model.click";
import "rbtree_size_valid_value.click";
import "rbtree_size_rotate_set_parents.click";

spec enum SizedInsertContextDoubleFarPhase {
    Before(struct rb_node*, struct rb_node*, struct rb_node*, int32, int32, SizedTree),
    After(struct rb_node*, struct rb_node*, struct rb_node*, int32, int32, SizedTree),
}

function sized_context_double_far_pending(phase: SizedInsertContextDoubleFarPhase) -> int32 {
    match phase {
        SizedInsertContextDoubleFarPhase::Before(g, p, above, pv, gv, far) => 1,
        SizedInsertContextDoubleFarPhase::After(g, p, above, pv, gv, far) => 0,
    }
}

function sized_context_double_far_finish(phase: SizedInsertContextDoubleFarPhase) -> SizedInsertContextDoubleFarPhase {
    match phase {
        SizedInsertContextDoubleFarPhase::Before(g, p, above, pv, gv, far) => SizedInsertContextDoubleFarPhase::After(g, p, above, pv, gv, far),
        SizedInsertContextDoubleFarPhase::After(g, p, above, pv, gv, far) => SizedInsertContextDoubleFarPhase::After(g, p, above, pv, gv, far),
    }
}

function sized_context_double_far_before(g: struct rb_node*, p: struct rb_node*, n: struct rb_node*, above: struct rb_node*, pv: int32, gv: int32, far: SizedTree) -> SizedTree {
    SizedTree::Node(g, above, Color::Black, gv, SizedTree::Node(p, g, Color::Red, pv, far, SizedTree::Node(n, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty)
}

function sized_context_double_far_after(g: struct rb_node*, p: struct rb_node*, n: struct rb_node*, above: struct rb_node*, pv: int32, gv: int32, far: SizedTree) -> RbTree {
    RbTree::Node(n, above, Color::Black,
        RbTree::Node(p, n, Color::Red, sized_shape(far), RbTree::Empty),
        RbTree::Node(g, n, Color::Red, RbTree::Empty, RbTree::Empty))
}

function sized_context_double_far_expected(phase: SizedInsertContextDoubleFarPhase, node: struct rb_node*) -> RbTree {
    match phase {
        SizedInsertContextDoubleFarPhase::Before(g, p, above, pv, gv, far) => sized_context_double_far_after(g, p, node, above, pv, gv, far),
        SizedInsertContextDoubleFarPhase::After(g, p, above, pv, gv, far) => sized_context_double_far_after(g, p, node, above, pv, gv, far),
    }
}

// The checked shape retains every identity, including those in the far subtree.
theorem sized_context_double_far_preserves_inorder(g: struct rb_node*, p: struct rb_node*, node: struct rb_node*,
                                            above: struct rb_node*, pv: int32, gv: int32, far: SizedTree) {
    ensures rb_inorder(sized_context_double_far_after(g, p, node, above, pv, gv, far))
        == rb_inorder(sized_shape(sized_context_double_far_before(g, p, node, above, pv, gv, far))) by {
        apply(sized_context_double_subtree_preserves_inorder(g, p, node, above, 1, pv, gv, far, SizedTree::Empty, SizedTree::Empty, SizedTree::Empty));
        reveal(sized_context_double_far_before(g, p, node, above, pv, gv, far));
        rewrite(sized_context_double_far_before(g, p, node, above, pv, gv, far), SizedTree::Node(g, above, Color::Black(), gv, SizedTree::Node(p, g, Color::Red(), pv, far, SizedTree::Node(node, p, Color::Red(), 1, SizedTree::Empty(), SizedTree::Empty())), SizedTree::Empty()));
        reveal(sized_context_double_subtree_before(g, p, node, above, 1, pv, gv, far, SizedTree::Empty, SizedTree::Empty, SizedTree::Empty));
        reveal(sized_context_double_far_after(g, p, node, above, pv, gv, far));
        rewrite(sized_context_double_far_after(g, p, node, above, pv, gv, far), RbTree::Node(node, above, Color::Black(), RbTree::Node(p, node, Color::Red(), sized_shape(far), RbTree::Empty()), RbTree::Node(g, node, Color::Red(), RbTree::Empty(), RbTree::Empty())));
        reveal(sized_context_double_subtree_after(g, p, node, above, far, SizedTree::Empty, SizedTree::Empty, SizedTree::Empty));
        reveal(sized_shape(SizedTree::Empty));
        reveal(rb_reparent(RbTree::Empty, p));
        reveal(rb_reparent(RbTree::Empty, g));
        close();
    }
}

resource sized_insert_context_double_far_at(node: struct rb_node*, root: struct rb_root*) {
    field phase: SizedInsertContextDoubleFarPhase;
    field model: SizedTree;
    field context: SizedContext;
    field whole_model: SizedTree;
    match phase {
        SizedInsertContextDoubleFarPhase::Before(g, p, above, pv, gv, far) => {
            owns link: sized_link_at(g, root, gv);
            owns tree: sized_at(g);
            fact link.model == context;
            fact above == sized_context_parent(context, 0);
            fact tree.model == model;
            fact model == sized_context_double_far_before(g, p, node, above, pv, gv, far);
        },
        SizedInsertContextDoubleFarPhase::After(g, p, above, pv, gv, far) => {
            owns root->rb_node;
            owns whole: sized_at(root->rb_node);
            fact above == sized_context_parent(context, 0);
            fact whole.model == whole_model;
            fact sized_parent_is(whole.model, 0) == 1;
        },
    }
}

// Retain complete node observations through read-only C steps.
resource context_double_far_node_frame(p: struct rb_node*, up: struct rb_node*) {
    field color: Color;
    field word: uint64;
    field left: struct rb_node*;
    field right: struct rb_node*;
    owns p->__rb_parent_color;
    fact p->__rb_parent_color == word;
    fact p->__rb_parent_color == address(up) + (p->__rb_parent_color & 1);
    fact ((p->__rb_parent_color & ~3) as (struct rb_node*)) == up;
    fact (p->__rb_parent_color & 1) == color_bit(color);
    owns p->rb_left;
    owns p->rb_right;
    fact p->rb_left == left;
    fact p->rb_right == right;
    fact p->rb_left != p;
    fact p->rb_right != p;
}

resource context_double_far_tag(p: struct rb_node*, up: struct rb_node*) {
    field color: Color;
    field word: uint64;
    owns p->__rb_parent_color;
    fact p->__rb_parent_color == word;
    fact p->__rb_parent_color == address(up) + (p->__rb_parent_color & 1);
    fact ((p->__rb_parent_color & ~3) as (struct rb_node*)) == up;
    fact (p->__rb_parent_color & 1) == color_bit(color);
}

resource context_double_far_link(slot: struct rb_node**) {
    field child: struct rb_node*;
    owns *slot;
    fact *slot == child;
}

void insert::__rb_insert(struct rb_node* node, struct rb_root* root,
                  void (*augment_rotate)(struct rb_node*, struct rb_node*)) {
    requires RotateTreeRight(augment_rotate);
    requires RotateTreeLeft(augment_rotate);
    owns state: sized_insert_context_double_far_at(node, root);
    requires sized_context_double_far_pending(state.phase) == 1;
    ensures state.context == old(state.context);
    ensures state.whole_model == sized_plug(old(state.context), state.model);
    ensures state.phase == sized_context_double_far_finish(old(state.phase));
    ensures sized_shape(state.model) == sized_context_double_far_expected(old(state.phase), node);
} by {
    match state.phase {
        SizedInsertContextDoubleFarPhase::After(g, p, above, pv, gv, far) => {
            have sized_context_double_far_pending(state.phase) != 1 by {
                rewrite(state.phase, SizedInsertContextDoubleFarPhase::After(g, p, above, pv, gv, far));
                reveal(sized_context_double_far_pending(SizedInsertContextDoubleFarPhase::After(g, p, above, pv, gv, far)));
                rewrite(sized_context_double_far_pending(SizedInsertContextDoubleFarPhase::After(g, p, above, pv, gv, far)), (0 as int32)); close();
            }
            close();
        },
        SizedInsertContextDoubleFarPhase::Before(g, p, above, pv, gv, far) => {
            let { tree: tree, link: link } = unfold(state);
            reveal(sized_context_double_far_before(g, p, node, above, pv, gv, far));
            have tree.model == SizedTree::Node(g, above, Color::Black, gv, SizedTree::Node(p, g, Color::Red, pv, far, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty) by {
                rewrite(tree.model, sized_context_double_far_before(g, p, node, above, pv, gv, far));
                reveal(sized_context_double_far_before(g, p, node, above, pv, gv, far));
                rewrite(sized_context_double_far_before(g, p, node, above, pv, gv, far), SizedTree::Node(g, above, Color::Black(), gv, SizedTree::Node(p, g, Color::Red(), pv, far, SizedTree::Node(node, p, Color::Red(), 1, SizedTree::Empty(), SizedTree::Empty())), SizedTree::Empty())); close();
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
            let initial_parent = fold(context_double_far_node_frame(p, g), { color: Color::Red, word: p->__rb_parent_color, left: p->rb_left, right: p->rb_right });
            let initial_grandparent = fold(context_double_far_node_frame(g, above), { color: Color::Black, word: g->__rb_parent_color, left: g->rb_left, right: g->rb_right });
            step(); step(); step(); step();
            unfold(initial_grandparent);
            unfold(initial_parent);
            unfold(n_left); unfold(n_right);
            have node->rb_left == 0 by { close(); }
            have node->rb_right == 0 by { close(); }
            let n_left = fold(sized_at(0), { model: SizedTree::Empty });
            let n_right = fold(sized_at(0), { model: SizedTree::Empty });
            let focus = fold(sized_at(node), { model: SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), metadata: n_size, left: n_left, right: n_right });
            have p->rb_right == node by { close(); }
            have p->rb_left != p by {
                close();
            }
            have p->rb_right != p by {
                close();
            }
            let parent_tree = fold(sized_at(p), { model: SizedTree::Node(p, g, Color::Red, pv, far, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)), metadata: p_size, left: p_left, right: focus });
            have ((g->__rb_parent_color & ~3) as (struct rb_node*)) == above by close();
            let tree = fold(sized_at(g), { model: SizedTree::Node(g, above, Color::Black, gv, SizedTree::Node(p, g, Color::Red, pv, far, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty), metadata: g_size, left: parent_tree, right: g_right });
            have tree.model == old(state.model) by close();
            let state = fold(sized_insert_context_double_far_at(node, root), { phase: SizedInsertContextDoubleFarPhase::Before(g, p, above, pv, gv, far), model: old(state.model), context: old(state.context), whole_model: old(state.whole_model), tree: tree, link: link });
            step(); // Declare tmp before entering the C loop.
            loop {
                owns state: sized_insert_context_double_far_at(node, root);
                decreases 0;
                invariant node == old(node);
                invariant parent == p;
                invariant state.context == old(state.context);
                invariant p == old(g->rb_left);
                invariant state.phase == SizedInsertContextDoubleFarPhase::Before(g, p, above, pv, gv, far);
                invariant old(state.phase) == SizedInsertContextDoubleFarPhase::Before(g, p, above, pv, gv, far);
                invariant state.model == sized_context_double_far_before(g, p, node, above, pv, gv, far);
                initialize by close();
                maintain by {
                    let { tree: loop_tree, link: link } = unfold(state);
                    reveal(sized_context_double_far_before(g, p, node, above, pv, gv, far));
                    have loop_tree.model == SizedTree::Node(g, above, Color::Black, gv, SizedTree::Node(p, g, Color::Red, pv, far, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty) by {
                        rewrite(loop_tree.model, sized_context_double_far_before(g, p, node, above, pv, gv, far));
                        reveal(sized_context_double_far_before(g, p, node, above, pv, gv, far));
                        rewrite(sized_context_double_far_before(g, p, node, above, pv, gv, far), SizedTree::Node(g, above, Color::Black(), gv, SizedTree::Node(p, g, Color::Red(), pv, far, SizedTree::Node(node, p, Color::Red(), 1, SizedTree::Empty(), SizedTree::Empty())), SizedTree::Empty())); close();
                    }
                    let { metadata: g_size, left: parent_tree, right: g_right } = unfold(loop_tree);
                    let { metadata: p_size, left: p_left, right: focus } = unfold(parent_tree);
                    unfold(g_right);
                    let { checked: p_left } = certify_size(p->rb_left, { tree: p_left });
                    apply(sized_valid_value_nonnegative(far));
                    reveal(sized_value(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)));
                    reveal(sized_value(SizedTree::Node(p, g, Color::Red, pv, far, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))));
                    reveal(sized_value(SizedTree::Empty));
                    have to_integer(pv) == 2 + to_integer(sized_value(far)) by {
                        deduce(
                            to_integer(pv) == 1 + to_integer(sized_value(far)) + to_integer(sized_value(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))),
                            to_integer(sized_value(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))) == 1
                        );
                    }
                    have to_integer(gv) == 1 + to_integer(pv) by {
                        deduce(
                            to_integer(gv) == 1 + to_integer(sized_value(SizedTree::Node(p, g, Color::Red, pv, far, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)))) + to_integer(sized_value(SizedTree::Empty)),
                            to_integer(sized_value(SizedTree::Node(p, g, Color::Red, pv, far, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)))) == to_integer(pv),
                            to_integer(sized_value(SizedTree::Empty)) == 0
                        );
                    }
                    have -2147483648 <= to_integer(pv);
                    have to_integer(pv) <= 2147483647;
                    have to_integer(pv) - to_integer(1) >= -2147483648 by { deduce(
                        to_integer(pv) == 2 + to_integer(sized_value(far)),
                        0 <= to_integer(sized_value(far))
                    ); }
                    have to_integer(pv) - to_integer(1) <= 2147483647 by { deduce(to_integer(pv) <= 2147483647); }
                    have defined(pv - 1);
                    have to_integer(pv - 1) == to_integer(pv) - to_integer(1);
                    have to_integer(pv - 1) == 1 + to_integer(sized_value(far)) + to_integer(sized_value(SizedTree::Empty)) by { deduce(
                        to_integer(pv - 1) == to_integer(pv) - to_integer(1),
                        to_integer(pv) == 2 + to_integer(sized_value(far)),
                        to_integer(sized_value(SizedTree::Empty)) == 0
                    ); }
                    have 1 + to_integer(sized_value(far)) + to_integer(0) <= 2147483647 by { deduce(
                        to_integer(pv) == 2 + to_integer(sized_value(far)),
                        to_integer(pv) <= 2147483647
                    ); }
                    apply(size_children_fit(sized_value(far), 0));
                    let { metadata: n_size, left: n_left, right: n_right } = unfold(focus);
                    have separate(memory(g->__rb_parent_color), memory(node->__rb_parent_color)) by close();
                    have g != node by close();
                    let focus = fold(sized_at(node), { model: SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), metadata: n_size, left: n_left, right: n_right });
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
                    let loop_parent = fold(context_double_far_node_frame(p, g), { color: Color::Red, word: p->__rb_parent_color, left: p->rb_left, right: p->rb_right });
                    let loop_grandparent = fold(context_double_far_node_frame(g, above), { color: Color::Black, word: g->__rb_parent_color, left: g->rb_left, right: g->rb_right });
                    step(); step(); step(); step(); step(); step();
                    have gparent == g by close();
                    step();
                    unfold(loop_grandparent);
                    have gparent == g by close();
                    have parent == p by close();
                    let grandparent_tag = fold(context_double_far_tag(g, above), { color: Color::Black, word: g->__rb_parent_color });
                    let grandparent_left = fold(context_double_far_link(&g->rb_left), { child: g->rb_left });
                    let grandparent_right = fold(context_double_far_link(&g->rb_right), { child: g->rb_right });
                    step(); step(); step();
                    step(); // Load parent->rb_right into tmp after skipping the uncle case.
                    unfold(loop_parent);
                    have p->rb_right == node by close();
                    have tmp == node by close();
                    step();
                    let { metadata: n_size, left: n_left, right: n_right } = unfold(focus);
                    unfold(n_left); unfold(n_right);
                    have node->rb_left == 0 by close();
                    have node->rb_right == 0 by close();
                    let node_tag = fold(context_double_far_tag(node, p), { color: Color::Red, word: node->__rb_parent_color });
                    let outer_right = fold(context_double_far_link(&node->rb_right), { child: node->rb_right });
                    let parent_left = fold(context_double_far_link(&p->rb_left), { child: p->rb_left });
                    step(); step(); // Read the null middle child and store it in parent->rb_right.
                    have p->rb_right == 0 by close();
                    let parent_right = fold(context_double_far_link(&p->rb_right), { child: p->rb_right });
                    step(); // Put the old parent under the inner pivot.
                    have node->rb_left == p by close();
                    let inner_left = fold(context_double_far_link(&node->rb_left), { child: node->rb_left });
                    step(); step(); step(); // Skip the null child and update the old parent's tag.
                    unfold(parent_left); unfold(parent_right);
                    unfold(inner_left); unfold(outer_right); unfold(node_tag);
                    have p->rb_right == 0 by close();
                    let p_right = fold(sized_at(0), { model: SizedTree::Empty });
                    have p->__rb_parent_color == address(node) by close();
                    have ((p->__rb_parent_color & ~3) as (struct rb_node*)) == node by close();
                    have (p->__rb_parent_color & 1) == 0 by {
                        rewrite(p->__rb_parent_color, address(node)); deduce(aligned(node, 8));
                    }
                    have p->__rb_parent_color == address(node) + (p->__rb_parent_color & 1) by {
                        rewrite((p->__rb_parent_color & 1), 0);
                        rewrite(p->__rb_parent_color, address(node)); close();
                    }
                    have sized_parent_is(SizedTree::Empty, p) == 1 by {
                        reveal(sized_parent_is(SizedTree::Empty, p));
                        rewrite(sized_parent_is(SizedTree::Empty, p), (1 as int32)); close();
                    }
                    let demoted = fold(sized_recompute_at(p), { model: SizedTree::Node(p, node, Color::Red, pv, far, SizedTree::Empty), metadata: p_size, left: p_left, right: p_right });
                    have node->rb_right == 0 by close();
                    let other = fold(sized_at(0), { model: SizedTree::Empty });
                    have sized_parent_is(SizedTree::Node(p, node, Color::Red, pv, far, SizedTree::Empty), node) == 1 by { reveal(sized_parent_is(SizedTree::Node(p, node, Color::Red, pv, far, SizedTree::Empty), node)); rewrite(sized_parent_is(SizedTree::Node(p, node, Color::Red, pv, far, SizedTree::Empty), node), ((if node == node { 1 } else { 0 }) as int32)); close(); }
                    have sized_parent_is(SizedTree::Empty, node) == 1 by { reveal(sized_parent_is(SizedTree::Empty, node)); rewrite(sized_parent_is(SizedTree::Empty, node), (1 as int32)); close(); }
                    reveal(sized_value(SizedTree::Node(p, node, Color::Red, pv, far, SizedTree::Empty)));
                    reveal(sized_left(SizedTree::Node(p, node, Color::Red, pv, far, SizedTree::Empty)));
                    reveal(sized_right(SizedTree::Node(p, node, Color::Red, pv, far, SizedTree::Empty)));
                    reveal(sized_value(SizedTree::Empty));
                    have to_integer(sized_value(SizedTree::Node(p, node, Color::Red, pv, far, SizedTree::Empty))) == 2 + to_integer(sized_value(sized_left(SizedTree::Node(p, node, Color::Red, pv, far, SizedTree::Empty)))) + to_integer(sized_value(sized_right(SizedTree::Node(p, node, Color::Red, pv, far, SizedTree::Empty)))) + to_integer(sized_value(SizedTree::Empty)) by {
                        rewrite(sized_value(SizedTree::Node(p, node, Color::Red, pv, far, SizedTree::Empty)), pv);
                        rewrite(sized_left(SizedTree::Node(p, node, Color::Red, pv, far, SizedTree::Empty)), far);
                        rewrite(sized_right(SizedTree::Node(p, node, Color::Red, pv, far, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    let rotated = fold(sized_rotation_left_at(p, node), { model: SizedTree::Node(node, p, Color::Red, 1, SizedTree::Node(p, node, Color::Red, pv, far, SizedTree::Empty), SizedTree::Empty), metadata: n_size, demoted: demoted, other: other });
                    reveal(sized_left(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Node(p, node, Color::Red, pv, far, SizedTree::Empty), SizedTree::Empty)));
                    let { checked: first } = step(RotateTreeLeft, { tree: rotated });
                    let { checked: first } = certify_size(node, { tree: first });
                    reveal(sized_counts_valid(SizedTree::Empty));
                    apply(sized_valid_node(p, node, Color::Red, pv - 1, far, SizedTree::Empty));
                    reveal(sized_value(SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty)));
                    have to_integer(pv) == 1 + to_integer(sized_value(SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty))) + to_integer(sized_value(SizedTree::Empty)) by {
                        rewrite(sized_value(SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty)), pv - 1);
                        rewrite(sized_value(SizedTree::Empty), 0);
                        deduce(to_integer(pv - 1) == to_integer(pv) - to_integer(1));
                    }
                    apply(sized_valid_node(node, p, Color::Red, pv, SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty), SizedTree::Empty));
                    have sized_shape(first.model) == sized_shape(SizedTree::Node(node, p, Color::Red, pv, SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty), SizedTree::Empty)) by {
                        rewrite(sized_shape(first.model), sized_shape(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Node(p, node, Color::Red, pv, far, SizedTree::Empty), SizedTree::Empty)));
                        reveal(sized_shape(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Node(p, node, Color::Red, pv, far, SizedTree::Empty), SizedTree::Empty)));
                        rewrite(sized_shape(SizedTree::Node(node, p, Color::Red, 1, SizedTree::Node(p, node, Color::Red, pv, far, SizedTree::Empty), SizedTree::Empty)), RbTree::Node(node, p, Color::Red(), sized_shape(SizedTree::Node(p, node, Color::Red(), pv, far, SizedTree::Empty())), sized_shape(SizedTree::Empty())));
                        reveal(sized_shape(SizedTree::Node(node, p, Color::Red, pv, SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty), SizedTree::Empty)));
                        rewrite(sized_shape(SizedTree::Node(node, p, Color::Red, pv, SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty), SizedTree::Empty)), RbTree::Node(node, p, Color::Red(), sized_shape(SizedTree::Node(p, node, Color::Red(), (pv - 1), far, SizedTree::Empty())), sized_shape(SizedTree::Empty())));
                        reveal(sized_shape(SizedTree::Node(p, node, Color::Red, pv, far, SizedTree::Empty)));
                        rewrite(sized_shape(SizedTree::Node(p, node, Color::Red, pv, far, SizedTree::Empty)), RbTree::Node(p, node, Color::Red(), sized_shape(far), sized_shape(SizedTree::Empty())));
                        reveal(sized_shape(SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty)));
                        rewrite(sized_shape(SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty)), RbTree::Node(p, node, Color::Red(), sized_shape(far), sized_shape(SizedTree::Empty()))); close();
                    }
                    apply(sized_model_unique(first.model, SizedTree::Node(node, p, Color::Red, pv, SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty), SizedTree::Empty)));
                    have first.model == SizedTree::Node(node, p, Color::Red, pv, SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty), SizedTree::Empty) by { close(); }
                    let { metadata: n_size, left: parent_subtree, right: outer_empty } = unfold(first);
                    unfold(outer_empty);
                    let { metadata: p_size, left: far_subtree, right: p_empty_right } = unfold(parent_subtree);
                    have node->rb_left == p by close();
                    let parent_subtree = fold(sized_at(p), { model: SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty), metadata: p_size, left: far_subtree, right: p_empty_right });
                    let kept_left = fold(context_double_far_link(&node->rb_left), { child: p });
                    unfold(grandparent_left);
                    step(); step(); step(); // Select the pivot and store the null outer middle child.
                    have parent == node by close();
                    have g->rb_left == 0 by close();
                    let kept_g_left = fold(context_double_far_link(&g->rb_left), { child: g->rb_left });
                    step(); // Put the grandparent under the promoted pivot.
                    have node->rb_right == g by close();
                    let kept_right = fold(context_double_far_link(&node->rb_right), { child: node->rb_right });
                    step(); step(); // The outer middle child is null.
                    unfold(grandparent_tag);
                    have g->__rb_parent_color == address(above) + 1 by close();
                    unfold(g_size);
                    have sized_context_parent_word(link.model, g->__rb_parent_color) == 1 by {
                        apply(sized_context_parent_word_black(link.model, above, g->__rb_parent_color));
                    }
                    let before_parent_update = statement(1).statement(4).statement(6).entry;
                    have ((g->__rb_parent_color & ~3) as (struct rb_node*)) == above by close();
                    have ((g->__rb_parent_color & ~3) as (struct rb_node*)) == sized_context_parent(link.model, 0) by {
                        rewrite(sized_context_parent(link.model, 0), above); close();
                    }
                    let { after: link } = step(insert::__rb_rotate_set_parents, { c: link });
                    let g_size = fold(size_metadata(g), { value: gv });
                    unfold(kept_g_left); unfold(grandparent_right);
                    unfold(kept_left); unfold(kept_right);
                    have g->rb_left == 0 by close();
                    have g->rb_right == 0 by close();
                    let g_left = fold(sized_at(0), { model: SizedTree::Empty });
                    let g_right = fold(sized_at(0), { model: SizedTree::Empty });
                    let demoted = fold(sized_recompute_at(g), {
                        model: SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty),
                        metadata: g_size, left: g_left, right: g_right
                    });
                    have node->rb_left == p by close();
                    have node->rb_right == g by close();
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
                    have sized_parent_is(SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty), node) == 1 by {
                        reveal(sized_parent_is(SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty), node));
                        rewrite(sized_parent_is(SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty), node), ((if node == node { 1 } else { 0 }) as int32)); close();
                    }
                    have sized_parent_is(SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty), node) == 1 by {
                        reveal(sized_parent_is(SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty), node));
                        rewrite(sized_parent_is(SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty), node), ((if node == node { 1 } else { 0 }) as int32)); close();
                    }
                    reveal(sized_value(SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)));
                    reveal(sized_left(SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)));
                    reveal(sized_right(SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)));
                    reveal(sized_value(SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty)));
                    have to_integer(sized_value(SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))) == 2 + to_integer(sized_value(sized_left(SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)))) + to_integer(sized_value(sized_right(SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)))) + to_integer(sized_value(SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty))) by {
                        rewrite(sized_value(SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)), gv);
                        rewrite(sized_left(SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_right(SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty)), pv - 1);
                        rewrite(sized_value(SizedTree::Empty), 0);
                        deduce(
                            to_integer(gv) == 1 + to_integer(pv),
                            to_integer(pv - 1) == to_integer(pv) - to_integer(1)
                        );
                    }
                    let second_rotated = fold(sized_rotation_right_at(g, node), {
                        model: SizedTree::Node(node, above, Color::Black, pv, SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)),
                        metadata: n_size, other: parent_subtree, demoted: demoted
                    });
                    reveal(sized_right(SizedTree::Node(node, above, Color::Black, pv, SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))));
                    reveal(sized_left(SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)));
                    reveal(sized_right(SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)));
                    reveal(sized_value(SizedTree::Empty));
                    have 0 <= sized_value(sized_left(sized_right(SizedTree::Node(node, above, Color::Black, pv, SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))))) by {
                        rewrite(sized_right(SizedTree::Node(node, above, Color::Black, pv, SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))), SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty));
                        rewrite(sized_left(SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    have 0 <= sized_value(sized_right(sized_right(SizedTree::Node(node, above, Color::Black, pv, SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))))) by {
                        rewrite(sized_right(SizedTree::Node(node, above, Color::Black, pv, SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))), SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty));
                        rewrite(sized_right(SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    have sized_value(sized_right(sized_right(SizedTree::Node(node, above, Color::Black, pv, SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))))) <= 2147483646 by {
                        rewrite(sized_right(SizedTree::Node(node, above, Color::Black, pv, SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))), SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty));
                        rewrite(sized_right(SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    have sized_value(sized_left(sized_right(SizedTree::Node(node, above, Color::Black, pv, SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))))) <= 2147483646 - sized_value(sized_right(sized_right(SizedTree::Node(node, above, Color::Black, pv, SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))))) by {
                        rewrite(sized_right(SizedTree::Node(node, above, Color::Black, pv, SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))), SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty));
                        rewrite(sized_left(SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_right(SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    let { checked: second } = step(RotateTreeRight, { tree: second_rotated });
                    have sized_shape(second.model) == sized_context_double_far_after(g, p, node, above, pv, gv, far) by {
                        rewrite(sized_shape(second.model), sized_shape(SizedTree::Node(node, above, Color::Black, pv, SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))));
                        reveal(sized_shape(SizedTree::Node(node, above, Color::Black, pv, SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))));
                        rewrite(sized_shape(SizedTree::Node(node, above, Color::Black, pv, SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty), SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))), RbTree::Node(node, above, Color::Black(), sized_shape(SizedTree::Node(p, node, Color::Red(), (pv - 1), far, SizedTree::Empty())), sized_shape(SizedTree::Node(g, node, Color::Red(), gv, SizedTree::Empty(), SizedTree::Empty()))));
                        reveal(sized_shape(SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty)));
                        rewrite(sized_shape(SizedTree::Node(p, node, Color::Red, pv - 1, far, SizedTree::Empty)), RbTree::Node(p, node, Color::Red(), sized_shape(far), sized_shape(SizedTree::Empty())));
                        reveal(sized_shape(SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)));
                        rewrite(sized_shape(SizedTree::Node(g, node, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)), RbTree::Node(g, node, Color::Red(), sized_shape(SizedTree::Empty()), sized_shape(SizedTree::Empty())));
                        reveal(sized_shape(SizedTree::Empty));
                        rewrite(sized_shape(SizedTree::Empty), RbTree::Empty());
                        reveal(sized_context_double_far_after(g, p, node, above, pv, gv, far));
                        rewrite(sized_context_double_far_after(g, p, node, above, pv, gv, far), RbTree::Node(node, above, Color::Black(), RbTree::Node(p, node, Color::Red(), sized_shape(far), RbTree::Empty()), RbTree::Node(g, node, Color::Red(), RbTree::Empty(), RbTree::Empty()))); close();
                    }
                    have rb_subtree_size(sized_context_double_far_after(g, p, node, above, pv, gv, far)) == to_integer(gv) by {
                        reveal(sized_context_double_far_after(g, p, node, above, pv, gv, far));
                        rewrite(sized_context_double_far_after(g, p, node, above, pv, gv, far), RbTree::Node(node, above, Color::Black(), RbTree::Node(p, node, Color::Red(), sized_shape(far), RbTree::Empty()), RbTree::Node(g, node, Color::Red(), RbTree::Empty(), RbTree::Empty())));
                        reveal(rb_subtree_size(RbTree::Node(node, above, Color::Black, RbTree::Node(p, node, Color::Red, sized_shape(far), RbTree::Empty), RbTree::Node(g, node, Color::Red, RbTree::Empty, RbTree::Empty))));
                        rewrite(rb_subtree_size(RbTree::Node(node, above, Color::Black, RbTree::Node(p, node, Color::Red, sized_shape(far), RbTree::Empty), RbTree::Node(g, node, Color::Red, RbTree::Empty, RbTree::Empty))), ((rb_subtree_size(RbTree::Node(p, node, Color::Red(), sized_shape(far), RbTree::Empty())) + rb_subtree_size(RbTree::Node(g, node, Color::Red(), RbTree::Empty(), RbTree::Empty())) + 1) : Integer));
                        reveal(rb_subtree_size(RbTree::Node(p, node, Color::Red, sized_shape(far), RbTree::Empty)));
                        rewrite(rb_subtree_size(RbTree::Node(p, node, Color::Red, sized_shape(far), RbTree::Empty)), ((rb_subtree_size(sized_shape(far)) + rb_subtree_size(RbTree::Empty()) + 1) : Integer)); reveal(rb_subtree_size(RbTree::Node(g, node, Color::Red, RbTree::Empty, RbTree::Empty))); rewrite(rb_subtree_size(RbTree::Node(g, node, Color::Red, RbTree::Empty, RbTree::Empty)), ((rb_subtree_size(RbTree::Empty()) + rb_subtree_size(RbTree::Empty()) + 1) : Integer));
                        reveal(rb_subtree_size(RbTree::Empty));
                        rewrite(rb_subtree_size(RbTree::Empty), (0 : Integer));
                        apply(sized_valid_value_matches_size(far));
                        deduce(
                            to_integer(gv) == 1 + to_integer(pv),
                            to_integer(pv) == 2 + to_integer(sized_value(far)),
                            to_integer(sized_value(far)) == rb_subtree_size(sized_shape(far))
                        );
                    }
                    have to_integer(sized_value(second.model)) == to_integer(gv) by {
                        rewrite(to_integer(sized_value(second.model)), rb_subtree_size(sized_shape(second.model)));
                        rewrite(sized_shape(second.model), sized_context_double_far_after(g, p, node, above, pv, gv, far)); close();
                    }
                    have sized_value(second.model) == gv;
                    apply(sized_parent_is_shape(second.model, above));
                    have rb_parent_is(sized_shape(second.model), above) == 1 by {
                        rewrite(sized_shape(second.model), sized_context_double_far_after(g, p, node, above, pv, gv, far));
                        reveal(sized_context_double_far_after(g, p, node, above, pv, gv, far));
                        rewrite(sized_context_double_far_after(g, p, node, above, pv, gv, far), RbTree::Node(node, above, Color::Black(), RbTree::Node(p, node, Color::Red(), sized_shape(far), RbTree::Empty()), RbTree::Node(g, node, Color::Red(), RbTree::Empty(), RbTree::Empty())));
                        reveal(rb_parent_is(RbTree::Node(node, above, Color::Black, RbTree::Node(p, node, Color::Red, sized_shape(far), RbTree::Empty), RbTree::Node(g, node, Color::Red, RbTree::Empty, RbTree::Empty)), above));
                        rewrite(rb_parent_is(RbTree::Node(node, above, Color::Black, RbTree::Node(p, node, Color::Red, sized_shape(far), RbTree::Empty), RbTree::Node(g, node, Color::Red, RbTree::Empty, RbTree::Empty)), above), ((if above == above { 1 } else { 0 }) as int32)); close();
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
                    let { whole: whole } = restore_sized_context(node, root->rb_node, 0, gv, { path: path, sub: second });
                    have whole.model == sized_plug(old(state.context), at(region(46).entry, second.model)) by { close(); }
                    let state = fold(sized_insert_context_double_far_at(node, root), {
                        phase: SizedInsertContextDoubleFarPhase::After(g, p, above, pv, gv, far), model: at(region(46).entry, second.model), context: old(state.context), whole_model: whole.model,
                        whole: whole
                    });
                    have state.context == old(state.context) by { close(); }
                    have state.whole_model == sized_plug(old(state.context), state.model) by { close(); }
                    have state.phase == sized_context_double_far_finish(old(state.phase)) by {
                        reveal(sized_context_double_far_finish(SizedInsertContextDoubleFarPhase::Before(g, p, above, pv, gv, far))); close();
                    }
                    have sized_shape(state.model) == sized_context_double_far_expected(old(state.phase), node) by {
                        rewrite(old(state.phase), SizedInsertContextDoubleFarPhase::Before(g, p, above, pv, gv, far));
                        reveal(sized_context_double_far_expected(SizedInsertContextDoubleFarPhase::Before(g, p, above, pv, gv, far), node));
                        rewrite(sized_context_double_far_expected(SizedInsertContextDoubleFarPhase::Before(g, p, above, pv, gv, far), node), sized_context_double_far_after(g, p, node, above, pv, gv, far)); close();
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
    owns state: sized_insert_context_double_far_at(node, root);
    requires sized_context_double_far_pending(state.phase) == 1;
    ensures state.context == old(state.context);
    ensures state.whole_model == sized_plug(old(state.context), state.model);
    ensures state.phase == sized_context_double_far_finish(old(state.phase));
    ensures sized_shape(state.model) == sized_context_double_far_expected(old(state.phase), node);
} by {
    step(insert::__rb_insert, { state: state });
}

void insert::rb_insert_augmented(struct rb_node* node, struct rb_root* root,
                         const struct rb_augment_callbacks* augment) {
    views augment->rotate;
    requires RotateTreeRight(augment->rotate);
    requires RotateTreeLeft(augment->rotate);
    owns state: sized_insert_context_double_far_at(node, root);
    requires sized_context_double_far_pending(state.phase) == 1;
    ensures state.context == old(state.context);
    ensures state.whole_model == sized_plug(old(state.context), state.model);
    ensures state.phase == sized_context_double_far_finish(old(state.phase));
    ensures sized_shape(state.model) == sized_context_double_far_expected(old(state.phase), node);
} by {
    step(insert::__rb_insert_augmented, { state: state });
}
