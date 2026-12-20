// Writable left-left insertion rotation with arbitrary focused child subtrees.
verifying "rb_insert_augmented.c" as insert;
verifying "rbtree_size_rotate.c";
verifying "rbtree_size_copy.c";
verifying "rbtree_size_compute.c";
import "rbtree_size_rotate_model.click";
import "rbtree_size_rotate_set_parents.click";

spec enum SizedInsertContextFocusPhase {
    Before(struct rb_node*, struct rb_node*, struct rb_node*, int32, int32, int32, SizedTree, SizedTree),
    After(struct rb_node*, struct rb_node*, struct rb_node*, int32, int32, int32, SizedTree, SizedTree),
}

function sized_context_focus_pending(phase: SizedInsertContextFocusPhase) -> int32 {
    match phase {
        SizedInsertContextFocusPhase::Before(g, p, above, nv, pv, gv, left, right) => 1,
        SizedInsertContextFocusPhase::After(g, p, above, nv, pv, gv, left, right) => 0,
    }
}

function sized_context_focus_finish(phase: SizedInsertContextFocusPhase) -> SizedInsertContextFocusPhase {
    match phase {
        SizedInsertContextFocusPhase::Before(g, p, above, nv, pv, gv, left, right) => SizedInsertContextFocusPhase::After(g, p, above, nv, pv, gv, left, right),
        SizedInsertContextFocusPhase::After(g, p, above, nv, pv, gv, left, right) => SizedInsertContextFocusPhase::After(g, p, above, nv, pv, gv, left, right),
    }
}

function sized_context_focus_before(g: struct rb_node*, p: struct rb_node*, n: struct rb_node*, above: struct rb_node*, nv: int32, pv: int32, gv: int32, left: SizedTree, right: SizedTree) -> SizedTree {
    SizedTree::Node(g, above, Color::Black, gv,
        SizedTree::Node(p, g, Color::Red, pv,
            SizedTree::Node(n, p, Color::Red, nv, left, right), SizedTree::Empty), SizedTree::Empty)
}

function sized_context_focus_after(g: struct rb_node*, p: struct rb_node*, n: struct rb_node*, above: struct rb_node*, left: SizedTree, right: SizedTree) -> RbTree {
    RbTree::Node(p, above, Color::Black,
        RbTree::Node(n, p, Color::Red, sized_shape(left), sized_shape(right)),
        RbTree::Node(g, p, Color::Red, RbTree::Empty, RbTree::Empty))
}

function sized_context_focus_expected(phase: SizedInsertContextFocusPhase, node: struct rb_node*) -> RbTree {
    match phase {
        SizedInsertContextFocusPhase::Before(g, p, above, nv, pv, gv, left, right) => sized_context_focus_after(g, p, node, above, left, right),
        SizedInsertContextFocusPhase::After(g, p, above, nv, pv, gv, left, right) => sized_context_focus_after(g, p, node, above, left, right),
    }
}


resource sized_insert_context_focus_at(node: struct rb_node*, root: struct rb_root*) {
    field phase: SizedInsertContextFocusPhase;
    field model: SizedTree;
    field context: SizedContext;
    field whole_model: SizedTree;
    match phase {
        SizedInsertContextFocusPhase::Before(g, p, above, nv, pv, gv, left, right) => {
            owns link: sized_link_at(g, root, gv);
            owns tree: sized_at(g);
            fact link.model == context;
            fact above == sized_context_parent(context, 0);
            fact tree.model == model;
            fact model == sized_context_focus_before(g, p, node, above, nv, pv, gv, left, right);
        },
        SizedInsertContextFocusPhase::After(g, p, above, nv, pv, gv, left, right) => {
            owns root->rb_node;
            owns whole: sized_at(root->rb_node);
            fact above == sized_context_parent(context, 0);
            fact whole.model == whole_model;
            fact sized_parent_is(whole.model, 0) == 1;
        },
    }
}

// Retain complete node observations through read-only C steps.
resource context_focus_node_frame(p: struct rb_node*, up: struct rb_node*) {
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

resource context_focus_tag(p: struct rb_node*, up: struct rb_node*) {
    field color: Color;
    field word: uint64;
    owns p->__rb_parent_color;
    fact p->__rb_parent_color == word;
    fact p->__rb_parent_color == address(up) + (p->__rb_parent_color & 1);
    fact ((p->__rb_parent_color & ~3) as (struct rb_node*)) == up;
    fact (p->__rb_parent_color & 1) == color_bit(color);
}

resource context_focus_link(slot: struct rb_node**) {
    field child: struct rb_node*;
    owns *slot;
    fact *slot == child;
}

void insert::__rb_insert(struct rb_node* node, struct rb_root* root,
                  void (*augment_rotate)(struct rb_node*, struct rb_node*)) {
    requires RotateTreeRight(augment_rotate);
    owns state: sized_insert_context_focus_at(node, root);
    requires sized_context_focus_pending(state.phase) == 1;
    requires node->rb_left != node;
    requires node->rb_right != node;
    ensures state.context == old(state.context);
    ensures state.whole_model == sized_plug(old(state.context), state.model);
    ensures state.phase == sized_context_focus_finish(old(state.phase));
    ensures sized_shape(state.model) == sized_context_focus_expected(old(state.phase), node);
} by {
    match state.phase {
        SizedInsertContextFocusPhase::After(g, p, above, nv, pv, gv, left, right) => {
            have sized_context_focus_pending(state.phase) != 1 by {
                rewrite(state.phase, SizedInsertContextFocusPhase::After(g, p, above, nv, pv, gv, left, right));
                reveal(sized_context_focus_pending(SizedInsertContextFocusPhase::After(g, p, above, nv, pv, gv, left, right)));
                rewrite(sized_context_focus_pending(SizedInsertContextFocusPhase::After(g, p, above, nv, pv, gv, left, right)), (0 as int32)); close();
            }
            close();
        },
        SizedInsertContextFocusPhase::Before(g, p, above, nv, pv, gv, left, right) => {
            let { tree: tree, link: link } = unfold(state);
            reveal(sized_context_focus_before(g, p, node, above, nv, pv, gv, left, right));
            have tree.model == SizedTree::Node(g, above, Color::Black, gv,
                SizedTree::Node(p, g, Color::Red, pv,
                    SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Empty), SizedTree::Empty) by {
                rewrite(tree.model, sized_context_focus_before(g, p, node, above, nv, pv, gv, left, right));
                reveal(sized_context_focus_before(g, p, node, above, nv, pv, gv, left, right));
                rewrite(sized_context_focus_before(g, p, node, above, nv, pv, gv, left, right), SizedTree::Node(g, above, Color::Black(), gv, SizedTree::Node(p, g, Color::Red(), pv, SizedTree::Node(node, p, Color::Red(), nv, left, right), SizedTree::Empty()), SizedTree::Empty())); close();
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
            let initial_focus = fold(context_focus_node_frame(node, p), { color: Color::Red, word: node->__rb_parent_color, left: node->rb_left, right: node->rb_right });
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
            let initial_parent = fold(context_focus_node_frame(p, g), { color: Color::Red, word: p->__rb_parent_color, left: p->rb_left, right: p->rb_right });
            let initial_grandparent = fold(context_focus_node_frame(g, above), { color: Color::Black, word: g->__rb_parent_color, left: g->rb_left, right: g->rb_right });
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
            let parent_tree = fold(sized_at(p), { model: SizedTree::Node(p, g, Color::Red, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Empty), metadata: p_size, left: focus, right: p_right });
            have ((g->__rb_parent_color & ~3) as (struct rb_node*)) == above by close();
            let tree = fold(sized_at(g), { model: SizedTree::Node(g, above, Color::Black, gv, SizedTree::Node(p, g, Color::Red, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Empty), SizedTree::Empty), metadata: g_size, left: parent_tree, right: g_right });
            have tree.model == old(state.model) by close();
            let state = fold(sized_insert_context_focus_at(node, root), { phase: SizedInsertContextFocusPhase::Before(g, p, above, nv, pv, gv, left, right), model: old(state.model), context: old(state.context), whole_model: old(state.whole_model), tree: tree, link: link });
            step(); // Declare tmp before the C loop.
            loop {
                owns state: sized_insert_context_focus_at(node, root);
                decreases 0;
                invariant node == old(node);
                invariant parent == p;
                invariant state.context == old(state.context);
                invariant p == old(g->rb_left);
                invariant state.phase == SizedInsertContextFocusPhase::Before(g, p, above, nv, pv, gv, left, right);
                invariant old(state.phase) == SizedInsertContextFocusPhase::Before(g, p, above, nv, pv, gv, left, right);
                invariant state.model == sized_context_focus_before(g, p, node, above, nv, pv, gv, left, right);
                initialize by close();
                maintain by {
                    let { tree: loop_tree, link: link } = unfold(state);
                    reveal(sized_context_focus_before(g, p, node, above, nv, pv, gv, left, right));
                    have loop_tree.model == SizedTree::Node(g, above, Color::Black, gv,
                        SizedTree::Node(p, g, Color::Red, pv,
                            SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Empty), SizedTree::Empty) by {
                        rewrite(loop_tree.model, sized_context_focus_before(g, p, node, above, nv, pv, gv, left, right));
                        reveal(sized_context_focus_before(g, p, node, above, nv, pv, gv, left, right));
                        rewrite(sized_context_focus_before(g, p, node, above, nv, pv, gv, left, right), SizedTree::Node(g, above, Color::Black(), gv, SizedTree::Node(p, g, Color::Red(), pv, SizedTree::Node(node, p, Color::Red(), nv, left, right), SizedTree::Empty()), SizedTree::Empty())); close();
                    }
                    let { metadata: g_size, left: parent_tree, right: g_right } = unfold(loop_tree);
                    let { metadata: p_size, left: focus, right: p_right } = unfold(parent_tree);
                    unfold(g_right); unfold(p_right);
                    let { metadata: n_size, left: n_left, right: n_right } = unfold(focus);
                    let focus = fold(sized_at(node), { model: SizedTree::Node(node, p, Color::Red, nv, left, right), metadata: n_size, left: n_left, right: n_right });
                    let { checked: focus } = certify_size(node, { tree: focus });
                    reveal(sized_value(SizedTree::Node(node, p, Color::Red, nv, left, right)));
                    reveal(sized_value(SizedTree::Node(p, g, Color::Red, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Empty)));
                    reveal(sized_value(SizedTree::Empty));
                    have to_integer(gv) == 2 + to_integer(nv) by {
                        deduce(
                            to_integer(gv) == 1 + to_integer(pv) + to_integer(sized_value(SizedTree::Empty)),
                            to_integer(pv) == 1 + to_integer(nv) + to_integer(sized_value(SizedTree::Empty)),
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
                    let loop_parent = fold(context_focus_node_frame(p, g), { color: Color::Red, word: p->__rb_parent_color, left: node, right: 0u64 as (struct rb_node*) });
                    let loop_grandparent = fold(context_focus_node_frame(g, above), { color: Color::Black, word: g->__rb_parent_color, left: p, right: 0u64 as (struct rb_node*) });
                    step(); step(); step(); step(); step(); step();
                    have gparent == g by close();
                    step();
                    unfold(loop_grandparent); unfold(loop_parent);
                    have gparent == g by { close(); }
                    have parent == p by { close(); }
                    have p->rb_left == node by close();
                    have parent->rb_left == node by { rewrite(parent, p); close(); }
                    have p->rb_right == 0 by close();
                    have parent->rb_right == 0 by { rewrite(parent, p); close(); }
                    have g->rb_right == 0 by close();
                    let rotating_tag = fold(context_focus_tag(g, above), { color: Color::Black, word: g->__rb_parent_color });
                    let kept_g_right = fold(context_focus_link(&g->rb_right), { child: g->rb_right });
                    let kept_p_left = fold(context_focus_link(&p->rb_left), { child: p->rb_left });
                    step(); step(); step();
                    have tmp == 0 by close();
                    have node != 0 by close();
                    step(); step(); step();
                    step(); // Store the null middle child in gparent->rb_left.
                    have g->rb_left == 0 by close();
                    let kept_g_left = fold(context_focus_link(&g->rb_left), { child: g->rb_left });
                    step(); // Put the old grandparent under the promoted parent.
                    have p->rb_right == g by close();
                    let kept_p_right = fold(context_focus_link(&p->rb_right), { child: p->rb_right });
                    step(); step(); // The middle child is null.
                    unfold(rotating_tag);
                    have gparent->__rb_parent_color == address(above) + 1 by { rewrite(gparent, g); close(); }
                    unfold(g_size);
                    have sized_context_parent_word(link.model, gparent->__rb_parent_color) == 1 by {
                        apply(sized_context_parent_word_black(link.model, above, gparent->__rb_parent_color));
                    }
                    let before_parent_update = statement(1).statement(4).statement(6).entry;
                    have ((gparent->__rb_parent_color & ~3) as (struct rb_node*)) == above by { rewrite(gparent, g); close(); }
                    have ((gparent->__rb_parent_color & ~3) as (struct rb_node*)) == sized_context_parent(link.model, 0) by {
                        rewrite(sized_context_parent(link.model, 0), above); close();
                    }
                    let { after: link } = step(insert::__rb_rotate_set_parents, { c: link });
                    let g_size = fold(size_metadata(g), { value: gv });
                    unfold(kept_g_left);
                    unfold(kept_g_right);
                    unfold(kept_p_left);
                    unfold(kept_p_right);
                    have g->rb_left == 0 by close();
                    have g->rb_right == 0 by close();
                    let p_right = fold(sized_at(0), { model: SizedTree::Empty });
                    let g_right = fold(sized_at(0), { model: SizedTree::Empty });
                    let demoted = fold(sized_recompute_at(g), {
                        model: SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty),
                        metadata: g_size, left: p_right, right: g_right
                    });
                    have p->rb_left == node by close();
                    have p->rb_right == g by close();
                    have parent == p by close();
                    have p->__rb_parent_color == at(before_parent_update, g->__rb_parent_color) by { close(); }
                    have p->__rb_parent_color == address(above) + (p->__rb_parent_color & 1) by {
                        rewrite(p->__rb_parent_color, at(before_parent_update, g->__rb_parent_color));
                        close();
                    }
                    have (p->__rb_parent_color & 1) == color_bit(Color::Black) by {
                        rewrite(p->__rb_parent_color, at(before_parent_update, g->__rb_parent_color));
                        close();
                    }
                    have sized_parent_is(SizedTree::Node(node, p, Color::Red, nv, left, right), p) == 1 by {
                        reveal(sized_parent_is(SizedTree::Node(node, p, Color::Red, nv, left, right), p));
                        rewrite(sized_parent_is(SizedTree::Node(node, p, Color::Red, nv, left, right), p), ((if p == p { 1 } else { 0 }) as int32)); close();
                    }
                    have sized_parent_is(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty), p) == 1 by {
                        reveal(sized_parent_is(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty), p));
                        rewrite(sized_parent_is(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty), p), ((if p == p { 1 } else { 0 }) as int32)); close();
                    }
                    have to_integer(sized_value(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))) == 2 + to_integer(sized_value(sized_left(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)))) + to_integer(sized_value(sized_right(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)))) + to_integer(sized_value(SizedTree::Node(node, p, Color::Red, nv, left, right))) by {
                        reveal(sized_value(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)));
                        rewrite(sized_value(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)), (gv as int32));
                        reveal(sized_left(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)));
                        rewrite(sized_left(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty());
                        reveal(sized_right(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)));
                        rewrite(sized_right(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty());
                        reveal(sized_value(SizedTree::Empty));
                        rewrite(sized_value(SizedTree::Empty), (0 as int32));
                        reveal(sized_value(SizedTree::Node(node, p, Color::Red, nv, left, right)));
                        rewrite(sized_value(SizedTree::Node(node, p, Color::Red, nv, left, right)), (nv as int32));
                        deduce(to_integer(gv) == 2 + to_integer(nv));
                    }
                    let rotated = fold(sized_rotation_right_at(g, p), {
                        model: SizedTree::Node(p, above, Color::Black, pv,
                            SizedTree::Node(node, p, Color::Red, nv, left, right),
                            SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)),
                        metadata: p_size, other: focus, demoted: demoted
                    });
                    reveal(sized_right(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))));
                    reveal(sized_left(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)));
                    reveal(sized_right(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)));
                    reveal(sized_value(SizedTree::Empty));
                    have 0 <= sized_value(sized_left(sized_right(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))))) by {
                        rewrite(sized_right(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty));
                        rewrite(sized_left(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    have 0 <= sized_value(sized_right(sized_right(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))))) by {
                        rewrite(sized_right(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty));
                        rewrite(sized_right(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    have sized_value(sized_right(sized_right(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))))) <= 2147483646 by {
                        rewrite(sized_right(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty));
                        rewrite(sized_right(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    have sized_value(sized_left(sized_right(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))))) <= 2147483646 - sized_value(sized_right(sized_right(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))))) by {
                        rewrite(sized_right(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty));
                        rewrite(sized_left(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_right(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    let { checked: checked } = step(RotateTreeRight, { tree: rotated });
                    have sized_shape(checked.model) == sized_context_focus_after(g, p, node, above, left, right) by {
                        rewrite(sized_shape(checked.model), sized_shape(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))));
                        reveal(sized_shape(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))));
                        rewrite(sized_shape(SizedTree::Node(p, above, Color::Black, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty))), RbTree::Node(p, above, Color::Black(), sized_shape(SizedTree::Node(node, p, Color::Red(), nv, left, right)), sized_shape(SizedTree::Node(g, p, Color::Red(), gv, SizedTree::Empty(), SizedTree::Empty()))));
                        reveal(sized_shape(SizedTree::Node(node, p, Color::Red, nv, left, right)));
                        rewrite(sized_shape(SizedTree::Node(node, p, Color::Red, nv, left, right)), RbTree::Node(node, p, Color::Red(), sized_shape(left), sized_shape(right)));
                        reveal(sized_shape(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)));
                        rewrite(sized_shape(SizedTree::Node(g, p, Color::Red, gv, SizedTree::Empty, SizedTree::Empty)), RbTree::Node(g, p, Color::Red(), sized_shape(SizedTree::Empty()), sized_shape(SizedTree::Empty())));
                        reveal(sized_shape(SizedTree::Empty));
                        rewrite(sized_shape(SizedTree::Empty), RbTree::Empty());
                        reveal(sized_context_focus_after(g, p, node, above, left, right));
                        rewrite(sized_context_focus_after(g, p, node, above, left, right), RbTree::Node(p, above, Color::Black(), RbTree::Node(node, p, Color::Red(), sized_shape(left), sized_shape(right)), RbTree::Node(g, p, Color::Red(), RbTree::Empty(), RbTree::Empty()))); close();
                    }
                    have rb_subtree_size(sized_context_focus_after(g, p, node, above, left, right)) == to_integer(gv) by {
                        reveal(sized_context_focus_after(g, p, node, above, left, right));
                        rewrite(sized_context_focus_after(g, p, node, above, left, right), RbTree::Node(p, above, Color::Black(), RbTree::Node(node, p, Color::Red(), sized_shape(left), sized_shape(right)), RbTree::Node(g, p, Color::Red(), RbTree::Empty(), RbTree::Empty())));
                        reveal(rb_subtree_size(RbTree::Node(p, above, Color::Black, RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right)), RbTree::Node(g, p, Color::Red, RbTree::Empty, RbTree::Empty))));
                        rewrite(rb_subtree_size(RbTree::Node(p, above, Color::Black, RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right)), RbTree::Node(g, p, Color::Red, RbTree::Empty, RbTree::Empty))), ((rb_subtree_size(RbTree::Node(node, p, Color::Red(), sized_shape(left), sized_shape(right))) + rb_subtree_size(RbTree::Node(g, p, Color::Red(), RbTree::Empty(), RbTree::Empty())) + 1) : Integer));
                        reveal(rb_subtree_size(RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right))));
                        rewrite(rb_subtree_size(RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right))), ((rb_subtree_size(sized_shape(left)) + rb_subtree_size(sized_shape(right)) + 1) : Integer));
                        reveal(rb_subtree_size(RbTree::Node(g, p, Color::Red, RbTree::Empty, RbTree::Empty)));
                        rewrite(rb_subtree_size(RbTree::Node(g, p, Color::Red, RbTree::Empty, RbTree::Empty)), ((rb_subtree_size(RbTree::Empty()) + rb_subtree_size(RbTree::Empty()) + 1) : Integer));
                        reveal(rb_subtree_size(RbTree::Empty));
                        rewrite(rb_subtree_size(RbTree::Empty), (0 : Integer));
                        reveal(sized_shape(SizedTree::Node(node, p, Color::Red, nv, left, right)));
                        deduce(
                            to_integer(gv) == 2 + to_integer(nv),
                            rb_subtree_size(sized_shape(left)) + rb_subtree_size(sized_shape(right)) + 1 == to_integer(nv)
                        );
                    }
                    have to_integer(sized_value(checked.model)) == to_integer(gv) by {
                        rewrite(to_integer(sized_value(checked.model)), rb_subtree_size(sized_shape(checked.model)));
                        rewrite(sized_shape(checked.model), sized_context_focus_after(g, p, node, above, left, right));
                        close();
                    }
                    have sized_value(checked.model) == gv;
                    apply(sized_parent_is_shape(checked.model, above));
                    have rb_parent_is(sized_shape(checked.model), above) == 1 by {
                        rewrite(sized_shape(checked.model), sized_context_focus_after(g, p, node, above, left, right));
                        reveal(sized_context_focus_after(g, p, node, above, left, right));
                        rewrite(sized_context_focus_after(g, p, node, above, left, right), RbTree::Node(p, above, Color::Black(), RbTree::Node(node, p, Color::Red(), sized_shape(left), sized_shape(right)), RbTree::Node(g, p, Color::Red(), RbTree::Empty(), RbTree::Empty())));
                        reveal(rb_parent_is(RbTree::Node(p, above, Color::Black, RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right)), RbTree::Node(g, p, Color::Red, RbTree::Empty, RbTree::Empty)), above));
                        rewrite(rb_parent_is(RbTree::Node(p, above, Color::Black, RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right)), RbTree::Node(g, p, Color::Red, RbTree::Empty, RbTree::Empty)), above), ((if above == above { 1 } else { 0 }) as int32)); close();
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
                    let state = fold(sized_insert_context_focus_at(node, root), {
                        phase: SizedInsertContextFocusPhase::After(g, p, above, nv, pv, gv, left, right), model: at(region(46).entry, checked.model), context: old(state.context), whole_model: whole.model,
                        whole: whole
                    });
                    have state.context == old(state.context) by { close(); }
                    have state.whole_model == sized_plug(old(state.context), state.model) by { close(); }
                    have state.phase == sized_context_focus_finish(old(state.phase)) by {
                        reveal(sized_context_focus_finish(SizedInsertContextFocusPhase::Before(g, p, above, nv, pv, gv, left, right))); close();
                    }
                    have sized_shape(state.model) == sized_context_focus_expected(old(state.phase), node) by {
                        rewrite(old(state.phase), SizedInsertContextFocusPhase::Before(g, p, above, nv, pv, gv, left, right));
                        reveal(sized_context_focus_expected(SizedInsertContextFocusPhase::Before(g, p, above, nv, pv, gv, left, right), node));
                        rewrite(sized_context_focus_expected(SizedInsertContextFocusPhase::Before(g, p, above, nv, pv, gv, left, right), node), sized_context_focus_after(g, p, node, above, left, right)); close();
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
    owns state: sized_insert_context_focus_at(node, root);
    requires sized_context_focus_pending(state.phase) == 1;
    requires node->rb_left != node;
    requires node->rb_right != node;
    ensures state.context == old(state.context);
    ensures state.whole_model == sized_plug(old(state.context), state.model);
    ensures state.phase == sized_context_focus_finish(old(state.phase));
    ensures sized_shape(state.model) == sized_context_focus_expected(old(state.phase), node);
} by {
    step(insert::__rb_insert, { state: state });
}

void insert::rb_insert_augmented(struct rb_node* node, struct rb_root* root,
                         const struct rb_augment_callbacks* augment) {
    views augment->rotate;
    requires RotateTreeRight(augment->rotate);
    owns state: sized_insert_context_focus_at(node, root);
    requires sized_context_focus_pending(state.phase) == 1;
    requires node->rb_left != node;
    requires node->rb_right != node;
    ensures state.context == old(state.context);
    ensures state.whole_model == sized_plug(old(state.context), state.model);
    ensures state.phase == sized_context_focus_finish(old(state.phase));
    ensures sized_shape(state.model) == sized_context_focus_expected(old(state.phase), node);
} by {
    have separate(state, memory(augment->rotate)) by close();
    step(insert::__rb_insert_augmented, { state: state });
}

// The rotation preserves every identity and its in-order position.
theorem sized_context_focus_rotation_preserves_inorder(g: struct rb_node*, p: struct rb_node*,
        node: struct rb_node*, above: struct rb_node*, nv: int32, pv: int32, gv: int32,
        left: SizedTree, right: SizedTree) {
    ensures rb_inorder(sized_context_focus_after(g, p, node, above, left, right))
        == rb_inorder(sized_shape(sized_context_focus_before(g, p, node, above, nv, pv, gv, left, right))) by {
        reveal(sized_context_focus_before(g, p, node, above, nv, pv, gv, left, right));
        rewrite(sized_context_focus_before(g, p, node, above, nv, pv, gv, left, right), SizedTree::Node(g, above, Color::Black(), gv, SizedTree::Node(p, g, Color::Red(), pv, SizedTree::Node(node, p, Color::Red(), nv, left, right), SizedTree::Empty()), SizedTree::Empty()));
        reveal(sized_shape(SizedTree::Node(g, above, Color::Black, gv, SizedTree::Node(p, g, Color::Red, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Empty), SizedTree::Empty)));
        rewrite(sized_shape(SizedTree::Node(g, above, Color::Black, gv, SizedTree::Node(p, g, Color::Red, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Empty), SizedTree::Empty)), RbTree::Node(g, above, Color::Black(), sized_shape(SizedTree::Node(p, g, Color::Red(), pv, SizedTree::Node(node, p, Color::Red(), nv, left, right), SizedTree::Empty())), sized_shape(SizedTree::Empty())));
        reveal(sized_shape(SizedTree::Node(p, g, Color::Red, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Empty)));
        rewrite(sized_shape(SizedTree::Node(p, g, Color::Red, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Empty)), RbTree::Node(p, g, Color::Red(), sized_shape(SizedTree::Node(node, p, Color::Red(), nv, left, right)), sized_shape(SizedTree::Empty())));
        reveal(sized_shape(SizedTree::Node(node, p, Color::Red, nv, left, right)));
        rewrite(sized_shape(SizedTree::Node(node, p, Color::Red, nv, left, right)), RbTree::Node(node, p, Color::Red(), sized_shape(left), sized_shape(right)));
        reveal(sized_shape(SizedTree::Empty));
        rewrite(sized_shape(SizedTree::Empty), RbTree::Empty());
        reveal(sized_context_focus_after(g, p, node, above, left, right));
        rewrite(sized_context_focus_after(g, p, node, above, left, right), RbTree::Node(p, above, Color::Black(), RbTree::Node(node, p, Color::Red(), sized_shape(left), sized_shape(right)), RbTree::Node(g, p, Color::Red(), RbTree::Empty(), RbTree::Empty())));
        reveal(rb_inorder(RbTree::Node(g, above, Color::Black, RbTree::Node(p, g, Color::Red, RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right)), RbTree::Empty), RbTree::Empty)));
        rewrite(rb_inorder(RbTree::Node(g, above, Color::Black, RbTree::Node(p, g, Color::Red, RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right)), RbTree::Empty), RbTree::Empty)), click::list::append(rb_inorder(RbTree::Node(p, g, Color::Red(), RbTree::Node(node, p, Color::Red(), sized_shape(left), sized_shape(right)), RbTree::Empty())), List<struct rb_node*>::Cons(g, rb_inorder(RbTree::Empty()))));
        reveal(rb_inorder(RbTree::Node(p, g, Color::Red, RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right)), RbTree::Empty)));
        rewrite(rb_inorder(RbTree::Node(p, g, Color::Red, RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right)), RbTree::Empty)), click::list::append(rb_inorder(RbTree::Node(node, p, Color::Red(), sized_shape(left), sized_shape(right))), List<struct rb_node*>::Cons(p, rb_inorder(RbTree::Empty()))));
        reveal(rb_inorder(RbTree::Node(p, above, Color::Black, RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right)), RbTree::Node(g, p, Color::Red, RbTree::Empty, RbTree::Empty))));
        rewrite(rb_inorder(RbTree::Node(p, above, Color::Black, RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right)), RbTree::Node(g, p, Color::Red, RbTree::Empty, RbTree::Empty))), click::list::append(rb_inorder(RbTree::Node(node, p, Color::Red(), sized_shape(left), sized_shape(right))), List<struct rb_node*>::Cons(p, rb_inorder(RbTree::Node(g, p, Color::Red(), RbTree::Empty(), RbTree::Empty())))));
        reveal(rb_inorder(RbTree::Node(g, p, Color::Red, RbTree::Empty, RbTree::Empty)));
        rewrite(rb_inorder(RbTree::Node(g, p, Color::Red, RbTree::Empty, RbTree::Empty)), click::list::append(rb_inorder(RbTree::Empty()), List<struct rb_node*>::Cons(g, rb_inorder(RbTree::Empty()))));
        reveal(rb_inorder(RbTree::Empty));
        rewrite(rb_inorder(RbTree::Empty), List<struct rb_node*>::Nil());
        apply(list::append_associative(rb_inorder(RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right))), List::Cons(p, List::Nil), List::Cons(g, List::Nil)));
        rewrite(list::append(list::append(rb_inorder(RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right))), List::Cons(p, List::Nil)), List::Cons(g, List::Nil)), list::append(rb_inorder(RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right))), list::append(List::Cons(p, List::Nil), List::Cons(g, List::Nil))));
        reveal(list::append(List::Cons(p, List::Nil), List::Cons(g, List::Nil)));
        rewrite(list::append(List::Cons(p, List::Nil), List::Cons(g, List::Nil)), List<struct rb_node*>::Cons(p, click::list::append(List<struct rb_node*>::Nil(), List<struct rb_node*>::Cons(g, List<struct rb_node*>::Nil()))));
        reveal(list::append(List::Nil, List::Cons(g, List::Nil)));
        rewrite(list::append(List::Nil, List::Cons(g, List::Nil)), List<struct rb_node*>::Cons(g, List<struct rb_node*>::Nil()));
        close();
    }
}
