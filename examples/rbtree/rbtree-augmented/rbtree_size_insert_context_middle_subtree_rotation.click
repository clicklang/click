// Left-left insertion rotation moves an arbitrary nonempty black subtree.
// The focused node retains arbitrary child subtrees and the context is owned.
verifying "rb_insert_augmented.c" as insert;
verifying "rbtree_size_rotate.c";
verifying "rbtree_size_copy.c";
verifying "rbtree_size_compute.c";
import "rbtree_size_rotate_model.click";
import "rbtree_size_rotate_set_parents.click";
import "rbtree_size_reparent_call.click";
import "rbtree_size_insert_middle_subtree_model.click";

spec enum SizedInsertContextMiddleSubtreePhase {
    Before(struct rb_node*, struct rb_node*, struct rb_node*, struct rb_node*, int32, int32, int32, int32, SizedTree, SizedTree, SizedTree, SizedTree),
    After(struct rb_node*, struct rb_node*, struct rb_node*, struct rb_node*, int32, int32, int32, int32, SizedTree, SizedTree, SizedTree, SizedTree),
}

function sized_context_middle_subtree_pending(phase: SizedInsertContextMiddleSubtreePhase) -> int32 {
    match phase {
        SizedInsertContextMiddleSubtreePhase::Before(g, p, m, above, nv, pv, gv, mv, left, right, middle_left, middle_right) => 1,
        SizedInsertContextMiddleSubtreePhase::After(g, p, m, above, nv, pv, gv, mv, left, right, middle_left, middle_right) => 0,
    }
}

function sized_context_middle_subtree_finish(phase: SizedInsertContextMiddleSubtreePhase) -> SizedInsertContextMiddleSubtreePhase {
    match phase {
        SizedInsertContextMiddleSubtreePhase::Before(g, p, m, above, nv, pv, gv, mv, left, right, middle_left, middle_right) => SizedInsertContextMiddleSubtreePhase::After(g, p, m, above, nv, pv, gv, mv, left, right, middle_left, middle_right),
        SizedInsertContextMiddleSubtreePhase::After(g, p, m, above, nv, pv, gv, mv, left, right, middle_left, middle_right) => SizedInsertContextMiddleSubtreePhase::After(g, p, m, above, nv, pv, gv, mv, left, right, middle_left, middle_right),
    }
}

function sized_context_middle_subtree_expected(phase: SizedInsertContextMiddleSubtreePhase, node: struct rb_node*) -> RbTree {
    match phase {
        SizedInsertContextMiddleSubtreePhase::Before(g, p, m, above, nv, pv, gv, mv, left, right, middle_left, middle_right) => sized_context_middle_subtree_after(g, p, m, node, above, left, right, middle_left, middle_right),
        SizedInsertContextMiddleSubtreePhase::After(g, p, m, above, nv, pv, gv, mv, left, right, middle_left, middle_right) => sized_context_middle_subtree_after(g, p, m, node, above, left, right, middle_left, middle_right),
    }
}


resource sized_insert_context_middle_subtree_at(node: struct rb_node*, root: struct rb_root*) {
    field phase: SizedInsertContextMiddleSubtreePhase;
    field model: SizedTree;
    field context: SizedContext;
    field whole_model: SizedTree;
    match phase {
        SizedInsertContextMiddleSubtreePhase::Before(g, p, m, above, nv, pv, gv, mv, left, right, middle_left, middle_right) => {
            owns link: sized_link_at(g, root, gv);
            owns tree: sized_at(g);
            fact link.model == context;
            fact above == sized_context_parent(context, 0);
            fact tree.model == model;
            fact model == sized_context_middle_subtree_before(g, p, m, node, above, nv, pv, gv, mv, left, right, middle_left, middle_right);
        },
        SizedInsertContextMiddleSubtreePhase::After(g, p, m, above, nv, pv, gv, mv, left, right, middle_left, middle_right) => {
            owns root->rb_node;
            owns whole: sized_at(root->rb_node);
            fact above == sized_context_parent(context, 0);
            fact whole.model == whole_model;
            fact sized_parent_is(whole.model, 0) == 1;
        },
    }
}

// Retain complete node observations through read-only C steps.
resource context_middle_subtree_node_frame(p: struct rb_node*, up: struct rb_node*) {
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

resource context_middle_subtree_tag(p: struct rb_node*, up: struct rb_node*) {
    field color: Color;
    field word: uint64;
    owns p->__rb_parent_color;
    fact p->__rb_parent_color == word;
    fact p->__rb_parent_color == address(up) + (p->__rb_parent_color & 1);
    fact ((p->__rb_parent_color & ~3) as (struct rb_node*)) == up;
    fact (p->__rb_parent_color & 1) == color_bit(color);
}

resource context_middle_subtree_link(slot: struct rb_node**) {
    field child: struct rb_node*;
    owns *slot;
    fact *slot == child;
}

void insert::__rb_insert(struct rb_node* node, struct rb_root* root,
                  void (*augment_rotate)(struct rb_node*, struct rb_node*)) {
    requires RotateTreeRight(augment_rotate);
    owns state: sized_insert_context_middle_subtree_at(node, root);
    requires sized_context_middle_subtree_pending(state.phase) == 1;
    requires node->rb_left != node;
    requires node->rb_right != node;
    ensures state.context == old(state.context);
    ensures state.whole_model == sized_plug(old(state.context), state.model);
    ensures state.phase == sized_context_middle_subtree_finish(old(state.phase));
    ensures sized_shape(state.model) == sized_context_middle_subtree_expected(old(state.phase), node);
} by {
    match state.phase {
        SizedInsertContextMiddleSubtreePhase::After(g, p, m, above, nv, pv, gv, mv, left, right, middle_left, middle_right) => {
            have sized_context_middle_subtree_pending(state.phase) != 1 by {
                rewrite(state.phase, SizedInsertContextMiddleSubtreePhase::After(g, p, m, above, nv, pv, gv, mv, left, right, middle_left, middle_right));
                reveal(sized_context_middle_subtree_pending(SizedInsertContextMiddleSubtreePhase::After(g, p, m, above, nv, pv, gv, mv, left, right, middle_left, middle_right)));
                rewrite(sized_context_middle_subtree_pending(SizedInsertContextMiddleSubtreePhase::After(g, p, m, above, nv, pv, gv, mv, left, right, middle_left, middle_right)), (0 as int32)); close();
            }
            close();
        },
        SizedInsertContextMiddleSubtreePhase::Before(g, p, m, above, nv, pv, gv, mv, left, right, middle_left, middle_right) => {
            let { tree: tree, link: link } = unfold(state);
            reveal(sized_context_middle_subtree_before(g, p, m, node, above, nv, pv, gv, mv, left, right, middle_left, middle_right));
            have tree.model == SizedTree::Node(g, above, Color::Black, gv,
                SizedTree::Node(p, g, Color::Red, pv,
                    SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(m, p, Color::Black, mv, middle_left, middle_right)), SizedTree::Empty) by {
                rewrite(tree.model, sized_context_middle_subtree_before(g, p, m, node, above, nv, pv, gv, mv, left, right, middle_left, middle_right));
                reveal(sized_context_middle_subtree_before(g, p, m, node, above, nv, pv, gv, mv, left, right, middle_left, middle_right));
                rewrite(sized_context_middle_subtree_before(g, p, m, node, above, nv, pv, gv, mv, left, right, middle_left, middle_right), SizedTree::Node(g, above, Color::Black(), gv, SizedTree::Node(p, g, Color::Red(), pv, SizedTree::Node(node, p, Color::Red(), nv, left, right), SizedTree::Node(m, p, Color::Black(), mv, middle_left, middle_right)), SizedTree::Empty())); close();
            }
            let { metadata: g_size, left: parent_tree, right: g_right } = unfold(tree);
            let { metadata: p_size, left: focus, right: p_right } = unfold(parent_tree);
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
            have node->rb_left != node by close();
            have node->rb_right != node by close();
            let initial_focus = fold(context_middle_subtree_node_frame(node, p), { color: Color::Red, word: node->__rb_parent_color, left: node->rb_left, right: node->rb_right });
            have p == g->rb_left by close();
            have p->__rb_parent_color == address(g) + (p->__rb_parent_color & 1) by {
                rewrite(p, g->rb_left);
                close();
            }
            have ((p->__rb_parent_color & ~3) as (struct rb_node *)) == g by {
                rewrite(p, g->rb_left);
                close();
            }
            have (p->__rb_parent_color & 1) == color_bit(Color::Red) by {
                rewrite(p, g->rb_left);
                close();
            }
            let initial_parent = fold(context_middle_subtree_node_frame(p, g), { color: Color::Red, word: p->__rb_parent_color, left: p->rb_left, right: p->rb_right });
            let initial_grandparent = fold(context_middle_subtree_node_frame(g, above), { color: Color::Black, word: g->__rb_parent_color, left: g->rb_left, right: g->rb_right });
            step(); step(); step(); step();
            unfold(initial_grandparent); unfold(initial_parent); unfold(initial_focus);
            let focus = fold(sized_at(node), { model: SizedTree::Node(node, p, Color::Red, nv, left, right), metadata: n_size, left: n_left, right: n_right });
            have p->rb_left == node by { close(); }
            have p->rb_left != p by {
                close();
            }
            have p->rb_right != p by {
                close();
            }
            let parent_tree = fold(sized_at(p), { model: SizedTree::Node(p, g, Color::Red, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(m, p, Color::Black, mv, middle_left, middle_right)), metadata: p_size, left: focus, right: p_right });
            have ((g->__rb_parent_color & ~3) as (struct rb_node*)) == above by close();
            let tree = fold(sized_at(g), { model: SizedTree::Node(g, above, Color::Black, gv, SizedTree::Node(p, g, Color::Red, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(m, p, Color::Black, mv, middle_left, middle_right)), SizedTree::Empty), metadata: g_size, left: parent_tree, right: g_right });
            have tree.model == old(state.model) by close();
            let state = fold(sized_insert_context_middle_subtree_at(node, root), { phase: SizedInsertContextMiddleSubtreePhase::Before(g, p, m, above, nv, pv, gv, mv, left, right, middle_left, middle_right), model: old(state.model), context: old(state.context), whole_model: old(state.whole_model), tree: tree, link: link });
            step(); // Declare tmp before the C loop.
            loop {
                owns state: sized_insert_context_middle_subtree_at(node, root);
                decreases 0;
                invariant node == old(node);
                invariant parent == p;
                invariant state.context == old(state.context);
                invariant p == old(g->rb_left);
                invariant state.phase == SizedInsertContextMiddleSubtreePhase::Before(g, p, m, above, nv, pv, gv, mv, left, right, middle_left, middle_right);
                invariant old(state.phase) == SizedInsertContextMiddleSubtreePhase::Before(g, p, m, above, nv, pv, gv, mv, left, right, middle_left, middle_right);
                invariant state.model == sized_context_middle_subtree_before(g, p, m, node, above, nv, pv, gv, mv, left, right, middle_left, middle_right);
                initialize by close();
                maintain by {
                    let { tree: loop_tree, link: link } = unfold(state);
                    reveal(sized_context_middle_subtree_before(g, p, m, node, above, nv, pv, gv, mv, left, right, middle_left, middle_right));
                    have loop_tree.model == SizedTree::Node(g, above, Color::Black, gv,
                        SizedTree::Node(p, g, Color::Red, pv,
                            SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(m, p, Color::Black, mv, middle_left, middle_right)), SizedTree::Empty) by {
                        rewrite(loop_tree.model, sized_context_middle_subtree_before(g, p, m, node, above, nv, pv, gv, mv, left, right, middle_left, middle_right));
                        reveal(sized_context_middle_subtree_before(g, p, m, node, above, nv, pv, gv, mv, left, right, middle_left, middle_right));
                        rewrite(sized_context_middle_subtree_before(g, p, m, node, above, nv, pv, gv, mv, left, right, middle_left, middle_right), SizedTree::Node(g, above, Color::Black(), gv, SizedTree::Node(p, g, Color::Red(), pv, SizedTree::Node(node, p, Color::Red(), nv, left, right), SizedTree::Node(m, p, Color::Black(), mv, middle_left, middle_right)), SizedTree::Empty())); close();
                    }
                    let { metadata: g_size, left: parent_tree, right: g_right } = unfold(loop_tree);
                    let { metadata: p_size, left: focus, right: p_right } = unfold(parent_tree);
                    unfold(g_right);
                    let { metadata: m_size, left: m_left, right: m_right } = unfold(p_right);
                    have p->rb_right == m by { close(); }
                    let { metadata: n_size, left: n_left, right: n_right } = unfold(focus);
                    have separate(memory(node->__rb_parent_color), memory(m->__rb_parent_color)) by { close(); }
                    have m != node by { close(); }
                    have separate(memory(m->__rb_parent_color), memory(g->__rb_parent_color)) by { close(); }
                    have m != g by { close(); }
                    let p_right = fold(sized_at(m), { model: SizedTree::Node(m, p, Color::Black, mv, middle_left, middle_right), metadata: m_size, left: m_left, right: m_right });
                    let focus = fold(sized_at(node), { model: SizedTree::Node(node, p, Color::Red, nv, left, right), metadata: n_size, left: n_left, right: n_right });
                    let { checked: focus } = certify_size(node, { tree: focus });
                    let { checked: p_right } = certify_size(p->rb_right, { tree: p_right });
                    reveal(sized_value(SizedTree::Node(node, p, Color::Red, nv, left, right)));
                    reveal(sized_value(SizedTree::Node(p, g, Color::Red, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(m, p, Color::Black, mv, middle_left, middle_right))));
                    reveal(sized_value(SizedTree::Empty));
                    reveal(sized_value(SizedTree::Node(m, p, Color::Black, mv, middle_left, middle_right)));
                    have to_integer(sized_value(SizedTree::Node(m, p, Color::Black, mv, middle_left, middle_right))) == to_integer(mv) by {
                        rewrite(sized_value(SizedTree::Node(m, p, Color::Black, mv, middle_left, middle_right)), mv); close();
                    }
                    have to_integer(gv) == 2 + to_integer(nv) + to_integer(mv) by {
                        deduce(
                            to_integer(gv) == 1 + to_integer(pv) + to_integer(sized_value(SizedTree::Empty)),
                            to_integer(pv) == 1 + to_integer(nv) + to_integer(sized_value(SizedTree::Node(m, p, Color::Black, mv, middle_left, middle_right))),
                            to_integer(sized_value(SizedTree::Node(m, p, Color::Black, mv, middle_left, middle_right))) == to_integer(mv),
                            to_integer(sized_value(SizedTree::Empty)) == 0
                        );
                    }
                    have rb_subtree_size(sized_shape(SizedTree::Node(node, p, Color::Red, nv, left, right))) == to_integer(nv) by close();
                    have rb_subtree_size(sized_shape(left)) + rb_subtree_size(sized_shape(right)) + 1 == to_integer(nv) by {
                        rewrite(to_integer(nv), rb_subtree_size(sized_shape(SizedTree::Node(node, p, Color::Red, nv, left, right))));
                        reveal(sized_shape(SizedTree::Node(node, p, Color::Red, nv, left, right)));
                        rewrite(sized_shape(SizedTree::Node(node, p, Color::Red, nv, left, right)), RbTree::Node(node, p, Color::Red(), sized_shape(left), sized_shape(right)));
                        reveal(rb_subtree_size(RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right))));
                        rewrite(rb_subtree_size(RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right))), ((rb_subtree_size(sized_shape(left)) + rb_subtree_size(sized_shape(right)) + 1) : Integer));
                        close();
                    }
                    have rb_subtree_size(sized_shape(SizedTree::Node(m, p, Color::Black, mv, middle_left, middle_right))) == to_integer(mv) by { close(); }
                    have rb_subtree_size(sized_shape(middle_left)) + rb_subtree_size(sized_shape(middle_right)) + 1 == to_integer(mv) by {
                        rewrite(to_integer(mv), rb_subtree_size(sized_shape(SizedTree::Node(m, p, Color::Black, mv, middle_left, middle_right))));
                        reveal(sized_shape(SizedTree::Node(m, p, Color::Black, mv, middle_left, middle_right)));
                        rewrite(sized_shape(SizedTree::Node(m, p, Color::Black, mv, middle_left, middle_right)), RbTree::Node(m, p, Color::Black(), sized_shape(middle_left), sized_shape(middle_right)));
                        reveal(rb_subtree_size(RbTree::Node(m, p, Color::Black, sized_shape(middle_left), sized_shape(middle_right))));
                        rewrite(rb_subtree_size(RbTree::Node(m, p, Color::Black, sized_shape(middle_left), sized_shape(middle_right))), ((rb_subtree_size(sized_shape(middle_left)) + rb_subtree_size(sized_shape(middle_right)) + 1) : Integer)); close();
                    }
                    apply(rb_subtree_size_nonnegative(sized_shape(SizedTree::Node(node, p, Color::Red, nv, left, right))));
                    apply(rb_subtree_size_nonnegative(sized_shape(SizedTree::Node(m, p, Color::Black, mv, middle_left, middle_right))));
                    have 0 <= to_integer(nv) by { deduce(
                        rb_subtree_size(sized_shape(SizedTree::Node(node, p, Color::Red, nv, left, right))) == to_integer(nv),
                        rb_subtree_size(sized_shape(SizedTree::Node(node, p, Color::Red, nv, left, right))) >= 0
                    ); }
                    have 0 <= to_integer(mv) by { deduce(
                        rb_subtree_size(sized_shape(SizedTree::Node(m, p, Color::Black, mv, middle_left, middle_right))) == to_integer(mv),
                        rb_subtree_size(sized_shape(SizedTree::Node(m, p, Color::Black, mv, middle_left, middle_right))) >= 0
                    ); }
                    have -2147483648 <= to_integer(gv);
                    have to_integer(gv) <= 2147483647;
                    have 1 + to_integer(mv) + to_integer(0) <= 2147483647 by { deduce(
                        to_integer(gv) == 2 + to_integer(nv) + to_integer(mv),
                        to_integer(nv) >= 0,
                        to_integer(gv) <= 2147483647
                    ); }
                    apply(size_children_fit(mv, 0));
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
                    let loop_parent = fold(context_middle_subtree_node_frame(p, g), { color: Color::Red, word: p->__rb_parent_color, left: p->rb_left, right: p->rb_right });
                    let loop_grandparent = fold(context_middle_subtree_node_frame(g, above), { color: Color::Black, word: g->__rb_parent_color, left: g->rb_left, right: g->rb_right });
                    step(); step(); step(); step(); step(); step();
                    have gparent == g by close();
                    step();
                    unfold(loop_grandparent); unfold(loop_parent);
                    have gparent == g by close();
                    have parent == p by close();
                    have p->rb_left == node by close();
                    have p->rb_right == m by close();
                    have g->rb_right == 0 by close();
                    let rotating_tag = fold(context_middle_subtree_tag(g, above), { color: Color::Black, word: g->__rb_parent_color });
                    let kept_g_right = fold(context_middle_subtree_link(&g->rb_right), { child: g->rb_right });
                    let kept_p_left = fold(context_middle_subtree_link(&p->rb_left), { child: node });
                    step(); step(); step(); // Skip the empty uncle.
                    have tmp == 0 by close();
                    step(); step(); step(); // Load the nonempty middle child and skip the inner rotation.
                    have tmp == m by close();
                    have tmp != 0 by close();
                    step(); // Transfer the middle child to the grandparent.
                    have g->rb_left == m by close();
                    let kept_g_left = fold(context_middle_subtree_link(&g->rb_left), { child: m });
                    step(); // Put the old grandparent under the promoted parent.
                    have p->rb_right == g by close();
                    let kept_p_right = fold(context_middle_subtree_link(&p->rb_right), { child: g });
                    step(); // Enter the nonnull middle-child branch.
                    let { after: p_right } = step(insert::rb_set_parent_color, { tree: p_right });
                    reveal(sized_reparent(SizedTree::Node(m, p, Color::Black, mv, middle_left, middle_right), g));
                    reveal(sized_recolor(SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), Color::Black));
                    have p_right.model == SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right) by close();
                    unfold(rotating_tag);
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
                    have p->__rb_parent_color == at(before_parent_update, g->__rb_parent_color) by { close(); }
                    have p->__rb_parent_color == address(above) + (p->__rb_parent_color & 1) by {
                        rewrite(p->__rb_parent_color, at(before_parent_update, g->__rb_parent_color)); close();
                    }
                    have (p->__rb_parent_color & 1) == color_bit(Color::Black) by {
                        rewrite(p->__rb_parent_color, at(before_parent_update, g->__rb_parent_color)); close();
                    }
                    let g_size = fold(size_metadata(g), { value: gv });
                    unfold(kept_g_left); unfold(kept_g_right);
                    unfold(kept_p_left); unfold(kept_p_right);
                    have g->rb_left == m by close();
                    have g->rb_right == 0 by close();
                    let g_right = fold(sized_at(0), { model: SizedTree::Empty });
                    reveal(sized_parent_is(SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), g));
                    let demoted = fold(sized_recompute_at(g), {
                        model: SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty),
                        metadata: g_size, left: p_right, right: g_right
                    });
                    have p->rb_left == node by close();
                    have p->rb_right == g by close();
                    have parent == p by close();
                    have sized_parent_is(SizedTree::Node(node, p, Color::Red, nv, left, right), p) == 1 by {
                        reveal(sized_parent_is(SizedTree::Node(node, p, Color::Red, nv, left, right), p));
                        rewrite(sized_parent_is(SizedTree::Node(node, p, Color::Red, nv, left, right), p), ((if p == p { 1 } else { 0 }) as int32)); close();
                    }
                    have sized_parent_is(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty), p) == 1 by {
                        reveal(sized_parent_is(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty), p));
                        rewrite(sized_parent_is(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty), p), ((if p == p { 1 } else { 0 }) as int32)); close();
                    }
                    have to_integer(sized_value(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty))) == 2 + to_integer(sized_value(sized_left(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty)))) + to_integer(sized_value(sized_right(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty)))) + to_integer(sized_value(SizedTree::Node(node, p, Color::Red, nv, left, right))) by {
                        reveal(sized_value(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty)));
                        rewrite(sized_value(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty)), (gv as int32));
                        reveal(sized_left(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty)));
                        rewrite(sized_left(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty)), SizedTree::Node(m, g, Color::Black(), mv, middle_left, middle_right));
                        reveal(sized_right(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty)));
                        rewrite(sized_right(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty)), SizedTree::Empty());
                        reveal(sized_value(SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right)));
                        rewrite(sized_value(SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right)), (mv as int32));
                        reveal(sized_value(SizedTree::Empty));
                        rewrite(sized_value(SizedTree::Empty), (0 as int32));
                        reveal(sized_value(SizedTree::Node(node, p, Color::Red, nv, left, right)));
                        rewrite(sized_value(SizedTree::Node(node, p, Color::Red, nv, left, right)), (nv as int32));
                        deduce(to_integer(gv) == 2 + to_integer(nv) + to_integer(mv));
                    }
                    let rotated = fold(sized_rotation_right_at(g, p), {
                        model: SizedTree::Node(p, above, Color::Black, pv,
                            SizedTree::Node(node, p, Color::Red, nv, left, right),
                            SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty)),
                        metadata: p_size, other: focus, demoted: demoted
                    });
                    reveal(sized_right(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty))));
                    reveal(sized_left(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty)));
                    reveal(sized_right(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty)));
                    reveal(sized_value(SizedTree::Empty));
                    have 0 <= sized_value(sized_left(sized_right(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty))))) by {
                        rewrite(sized_right(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty))), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty));
                        rewrite(sized_left(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty)), SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right));
                        reveal(sized_value(SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right)));
                        rewrite(sized_value(SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right)), (mv as int32)); close();
                    }
                    have 0 <= sized_value(sized_right(sized_right(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty))))) by {
                        rewrite(sized_right(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty))), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty));
                        rewrite(sized_right(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    have sized_value(sized_right(sized_right(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty))))) <= 2147483646 by {
                        rewrite(sized_right(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty))), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty));
                        rewrite(sized_right(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    have sized_value(sized_left(sized_right(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty))))) <= 2147483646 - sized_value(sized_right(sized_right(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty))))) by {
                        rewrite(sized_right(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty))), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty));
                        rewrite(sized_left(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty)), SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right));
                        rewrite(sized_right(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty)), SizedTree::Empty);
                        reveal(sized_value(SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right)));
                        rewrite(sized_value(SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right)), (mv as int32));
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    let { checked: checked } = step(RotateTreeRight, { tree: rotated });
                    have sized_shape(checked.model) == sized_context_middle_subtree_after(g, p, m, node, above, left, right, middle_left, middle_right) by {
                        rewrite(sized_shape(checked.model), sized_shape(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty))));
                        reveal(sized_shape(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty))));
                        rewrite(sized_shape(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty))), RbTree::Node(p, above, Color::Black(), sized_shape(SizedTree::Node(node, p, Color::Red(), nv, left, right)), sized_shape(SizedTree::Node(g, p, Color::Red(), gv, SizedTree::Node(m, g, Color::Black(), mv, middle_left, middle_right), SizedTree::Empty()))));
                        reveal(sized_shape(SizedTree::Node(node, p, Color::Red, nv, left, right)));
                        rewrite(sized_shape(SizedTree::Node(node, p, Color::Red, nv, left, right)), RbTree::Node(node, p, Color::Red(), sized_shape(left), sized_shape(right)));
                        reveal(sized_shape(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty)));
                        rewrite(sized_shape(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right), SizedTree::Empty)), RbTree::Node(g, p, Color::Red(), sized_shape(SizedTree::Node(m, g, Color::Black(), mv, middle_left, middle_right)), sized_shape(SizedTree::Empty())));
                        reveal(sized_shape(SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right)));
                        rewrite(sized_shape(SizedTree::Node(m, g, Color::Black, mv, middle_left, middle_right)), RbTree::Node(m, g, Color::Black(), sized_shape(middle_left), sized_shape(middle_right)));
                        reveal(sized_shape(SizedTree::Empty));
                        rewrite(sized_shape(SizedTree::Empty), RbTree::Empty());
                        reveal(sized_context_middle_subtree_after(g, p, m, node, above, left, right, middle_left, middle_right));
                        rewrite(sized_context_middle_subtree_after(g, p, m, node, above, left, right, middle_left, middle_right), RbTree::Node(p, above, Color::Black(), RbTree::Node(node, p, Color::Red(), sized_shape(left), sized_shape(right)), RbTree::Node(g, p, Color::Red(), RbTree::Node(m, g, Color::Black(), sized_shape(middle_left), sized_shape(middle_right)), RbTree::Empty()))); close();
                    }
                    have rb_subtree_size(sized_context_middle_subtree_after(g, p, m, node, above, left, right, middle_left, middle_right)) == to_integer(gv) by {
                        reveal(sized_context_middle_subtree_after(g, p, m, node, above, left, right, middle_left, middle_right));
                        rewrite(sized_context_middle_subtree_after(g, p, m, node, above, left, right, middle_left, middle_right), RbTree::Node(p, above, Color::Black(), RbTree::Node(node, p, Color::Red(), sized_shape(left), sized_shape(right)), RbTree::Node(g, p, Color::Red(), RbTree::Node(m, g, Color::Black(), sized_shape(middle_left), sized_shape(middle_right)), RbTree::Empty())));
                        reveal(rb_subtree_size(RbTree::Node(p, above, Color::Black, RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right)), RbTree::Node(g, p, Color::Red, RbTree::Node(m, g, Color::Black, sized_shape(middle_left), sized_shape(middle_right)), RbTree::Empty))));
                        rewrite(rb_subtree_size(RbTree::Node(p, above, Color::Black, RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right)), RbTree::Node(g, p, Color::Red, RbTree::Node(m, g, Color::Black, sized_shape(middle_left), sized_shape(middle_right)), RbTree::Empty))), ((rb_subtree_size(RbTree::Node(node, p, Color::Red(), sized_shape(left), sized_shape(right))) + rb_subtree_size(RbTree::Node(g, p, Color::Red(), RbTree::Node(m, g, Color::Black(), sized_shape(middle_left), sized_shape(middle_right)), RbTree::Empty())) + 1) : Integer));
                        reveal(rb_subtree_size(RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right))));
                        rewrite(rb_subtree_size(RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right))), ((rb_subtree_size(sized_shape(left)) + rb_subtree_size(sized_shape(right)) + 1) : Integer));
                        reveal(rb_subtree_size(RbTree::Node(g, p, Color::Red, RbTree::Node(m, g, Color::Black, sized_shape(middle_left), sized_shape(middle_right)), RbTree::Empty)));
                        rewrite(rb_subtree_size(RbTree::Node(g, p, Color::Red, RbTree::Node(m, g, Color::Black, sized_shape(middle_left), sized_shape(middle_right)), RbTree::Empty)), ((rb_subtree_size(RbTree::Node(m, g, Color::Black(), sized_shape(middle_left), sized_shape(middle_right))) + rb_subtree_size(RbTree::Empty()) + 1) : Integer));
                        reveal(rb_subtree_size(RbTree::Node(m, g, Color::Black, sized_shape(middle_left), sized_shape(middle_right))));
                        rewrite(rb_subtree_size(RbTree::Node(m, g, Color::Black, sized_shape(middle_left), sized_shape(middle_right))), ((rb_subtree_size(sized_shape(middle_left)) + rb_subtree_size(sized_shape(middle_right)) + 1) : Integer));
                        reveal(rb_subtree_size(RbTree::Empty));
                        rewrite(rb_subtree_size(RbTree::Empty), (0 : Integer));
                        reveal(sized_shape(SizedTree::Node(node, p, Color::Red, nv, left, right)));
                        deduce(
                            to_integer(gv) == 2 + to_integer(nv) + to_integer(mv),
                            rb_subtree_size(sized_shape(left)) + rb_subtree_size(sized_shape(right)) + 1 == to_integer(nv),
                            rb_subtree_size(sized_shape(middle_left)) + rb_subtree_size(sized_shape(middle_right)) + 1 == to_integer(mv)
                        );
                    }
                    have to_integer(sized_value(checked.model)) == to_integer(gv) by {
                        rewrite(to_integer(sized_value(checked.model)), rb_subtree_size(sized_shape(checked.model)));
                        rewrite(sized_shape(checked.model), sized_context_middle_subtree_after(g, p, m, node, above, left, right, middle_left, middle_right));
                        close();
                    }
                    have sized_value(checked.model) == gv;
                    apply(sized_parent_is_shape(checked.model, above));
                    have rb_parent_is(sized_shape(checked.model), above) == 1 by {
                        rewrite(sized_shape(checked.model), sized_context_middle_subtree_after(g, p, m, node, above, left, right, middle_left, middle_right));
                        reveal(sized_context_middle_subtree_after(g, p, m, node, above, left, right, middle_left, middle_right));
                        rewrite(sized_context_middle_subtree_after(g, p, m, node, above, left, right, middle_left, middle_right), RbTree::Node(p, above, Color::Black(), RbTree::Node(node, p, Color::Red(), sized_shape(left), sized_shape(right)), RbTree::Node(g, p, Color::Red(), RbTree::Node(m, g, Color::Black(), sized_shape(middle_left), sized_shape(middle_right)), RbTree::Empty())));
                        reveal(rb_parent_is(RbTree::Node(p, above, Color::Black, RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right)), RbTree::Node(g, p, Color::Red, RbTree::Node(m, g, Color::Black, sized_shape(middle_left), sized_shape(middle_right)), RbTree::Empty)), above));
                        rewrite(rb_parent_is(RbTree::Node(p, above, Color::Black, RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right)), RbTree::Node(g, p, Color::Red, RbTree::Node(m, g, Color::Black, sized_shape(middle_left), sized_shape(middle_right)), RbTree::Empty)), above), ((if above == above { 1 } else { 0 }) as int32)); close();
                    }
                    have sized_parent_is(checked.model, above) == 1 by {
                        rewrite(sized_parent_is(checked.model, above), rb_parent_is(sized_shape(checked.model), above));
                        close();
                    }
                    let { frames: path } = unfold(link);
                    have path.model == old(state.context) by { close(); }
                    have sized_parent_is(checked.model, sized_context_parent(path.model, 0)) == 1 by {
                        rewrite(path.model, old(state.context));
                        rewrite(sized_context_parent(old(state.context), 0), above);
                        close();
                    }
                    let { whole: whole } = restore_sized_context(p, root->rb_node, 0, gv, { path: path, sub: checked });
                    have whole.model == sized_plug(old(state.context), at(region(46).entry, checked.model)) by { close(); }
                    let state = fold(sized_insert_context_middle_subtree_at(node, root), {
                        phase: SizedInsertContextMiddleSubtreePhase::After(g, p, m, above, nv, pv, gv, mv, left, right, middle_left, middle_right), model: at(region(46).entry, checked.model), context: old(state.context), whole_model: whole.model,
                        whole: whole
                    });
                    have state.context == old(state.context) by { close(); }
                    have state.whole_model == sized_plug(old(state.context), state.model) by { close(); }
                    have state.phase == sized_context_middle_subtree_finish(old(state.phase)) by {
                        reveal(sized_context_middle_subtree_finish(SizedInsertContextMiddleSubtreePhase::Before(g, p, m, above, nv, pv, gv, mv, left, right, middle_left, middle_right))); close();
                    }
                    have sized_shape(state.model) == sized_context_middle_subtree_expected(old(state.phase), node) by {
                        rewrite(old(state.phase), SizedInsertContextMiddleSubtreePhase::Before(g, p, m, above, nv, pv, gv, mv, left, right, middle_left, middle_right));
                        reveal(sized_context_middle_subtree_expected(SizedInsertContextMiddleSubtreePhase::Before(g, p, m, above, nv, pv, gv, mv, left, right, middle_left, middle_right), node));
                        rewrite(sized_context_middle_subtree_expected(SizedInsertContextMiddleSubtreePhase::Before(g, p, m, above, nv, pv, gv, mv, left, right, middle_left, middle_right), node), sized_context_middle_subtree_after(g, p, m, node, above, left, right, middle_left, middle_right)); close();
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
    owns state: sized_insert_context_middle_subtree_at(node, root);
    requires sized_context_middle_subtree_pending(state.phase) == 1;
    requires node->rb_left != node;
    requires node->rb_right != node;
    ensures state.context == old(state.context);
    ensures state.whole_model == sized_plug(old(state.context), state.model);
    ensures state.phase == sized_context_middle_subtree_finish(old(state.phase));
    ensures sized_shape(state.model) == sized_context_middle_subtree_expected(old(state.phase), node);
} by {
    step(insert::__rb_insert, { state: state });
}

void insert::rb_insert_augmented(struct rb_node* node, struct rb_root* root,
                         const struct rb_augment_callbacks* augment) {
    views augment->rotate;
    requires RotateTreeRight(augment->rotate);
    owns state: sized_insert_context_middle_subtree_at(node, root);
    requires sized_context_middle_subtree_pending(state.phase) == 1;
    requires node->rb_left != node;
    requires node->rb_right != node;
    ensures state.context == old(state.context);
    ensures state.whole_model == sized_plug(old(state.context), state.model);
    ensures state.phase == sized_context_middle_subtree_finish(old(state.phase));
    ensures sized_shape(state.model) == sized_context_middle_subtree_expected(old(state.phase), node);
} by {
    have separate(state, memory(augment->rotate)) by close();
    step(insert::__rb_insert_augmented, { state: state });
}
