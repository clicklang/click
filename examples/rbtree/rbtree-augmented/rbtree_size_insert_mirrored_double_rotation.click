// Two writable insertion callbacks: a right-left three-node rotation at the root.
verifying "rb_insert_augmented.c" as insert;
verifying "rbtree_size_rotate.c";
verifying "rbtree_size_copy.c";
verifying "rbtree_size_compute.c";
import "rbtree_size_rotate_model.click";
import "rbtree_size_model_unique.click";
import "rbtree_size_insert_mirrored_double_parent.click";

resource mirrored_link(cell: struct rb_node**) {
    field child: struct rb_node*;
    owns *cell;
    fact *cell == child;
}

spec enum SizedInsertMirroredDoublePhase {
    Before(struct rb_node*, struct rb_node*),
    After(struct rb_node*, struct rb_node*),
}

function sized_mirrored_double_pending(phase: SizedInsertMirroredDoublePhase) -> int32 {
    match phase {
        SizedInsertMirroredDoublePhase::Before(g, p) => 1,
        SizedInsertMirroredDoublePhase::After(g, p) => 0,
    }
}

function sized_mirrored_double_finish(phase: SizedInsertMirroredDoublePhase) -> SizedInsertMirroredDoublePhase {
    match phase {
        SizedInsertMirroredDoublePhase::Before(g, p) => SizedInsertMirroredDoublePhase::After(g, p),
        SizedInsertMirroredDoublePhase::After(g, p) => SizedInsertMirroredDoublePhase::After(g, p),
    }
}

function sized_mirrored_double_before(g: struct rb_node*, p: struct rb_node*, n: struct rb_node*) -> SizedTree {
    SizedTree::Node(g, 0, Color::Black, 3, SizedTree::Empty, SizedTree::Node(p, g, Color::Red, 2, SizedTree::Node(n, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty))
}

function sized_mirrored_double_after(g: struct rb_node*, p: struct rb_node*, n: struct rb_node*) -> RbTree {
    RbTree::Node(n, 0, Color::Black, RbTree::Node(g, n, Color::Red, RbTree::Empty, RbTree::Empty), RbTree::Node(p, n, Color::Red, RbTree::Empty, RbTree::Empty))
}

function sized_mirrored_double_expected(phase: SizedInsertMirroredDoublePhase, node: struct rb_node*) -> RbTree {
    match phase {
        SizedInsertMirroredDoublePhase::Before(g, p) => sized_mirrored_double_after(g, p, node),
        SizedInsertMirroredDoublePhase::After(g, p) => sized_mirrored_double_after(g, p, node),
    }
}

resource sized_insert_mirrored_double_at(node: struct rb_node*, root: struct rb_root*) {
    field phase: SizedInsertMirroredDoublePhase;
    field model: SizedTree;
    match phase {
        SizedInsertMirroredDoublePhase::Before(g, p) => {
            owns root->rb_node;
            owns tree: sized_at(g);
            fact root->rb_node == g;
            fact tree.model == model;
            fact model == sized_mirrored_double_before(g, p, node);
        },
        SizedInsertMirroredDoublePhase::After(g, p) => {
            owns root->rb_node;
            owns tree: sized_at(node);
            fact root->rb_node == node;
            fact tree.model == model;
        },
    }
}

void insert::__rb_insert(struct rb_node* node, struct rb_root* root,
                  void (*augment_rotate)(struct rb_node*, struct rb_node*)) {
    requires RotateTreeLeft(augment_rotate);
    requires RotateTreeRight(augment_rotate);
    owns state: sized_insert_mirrored_double_at(node, root);
    requires sized_mirrored_double_pending(state.phase) == 1;
    ensures state.phase == sized_mirrored_double_finish(old(state.phase));
    ensures sized_shape(state.model) == sized_mirrored_double_expected(old(state.phase), node);
} by {
    match state.phase {
        SizedInsertMirroredDoublePhase::After(g, p) => {
            have sized_mirrored_double_pending(state.phase) != 1 by {
                rewrite(state.phase, SizedInsertMirroredDoublePhase::After(g, p));
                reveal(sized_mirrored_double_pending(SizedInsertMirroredDoublePhase::After(g, p))); close();
            }
            close();
        },
        SizedInsertMirroredDoublePhase::Before(g, p) => {
            let { tree: tree } = unfold(state);
            reveal(sized_mirrored_double_before(g, p, node));
            have tree.model == SizedTree::Node(g, 0, Color::Black, 3, SizedTree::Empty, SizedTree::Node(p, g, Color::Red, 2, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)) by {
                rewrite(tree.model, sized_mirrored_double_before(g, p, node));
                reveal(sized_mirrored_double_before(g, p, node)); close();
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
            have ((node->__rb_parent_color & ~3) as (struct rb_node *)) == p by { close(); }
            have p->rb_left == node by { close(); }
            have p->rb_right != p by { close(); }
            have p->rb_left != p by { close(); }
            have ((p->__rb_parent_color & ~3) as (struct rb_node *)) == g by { close(); }
            have ((g->__rb_parent_color & ~3) as (struct rb_node *)) == 0 by { close(); }
            have p == g->rb_right by close();
            have p->__rb_parent_color == address(g) + (p->__rb_parent_color & 1) by {
                rewrite(p, g->rb_right);
                close();
            }
            have (p->__rb_parent_color & 1) == color_bit(Color::Red) by {
                rewrite(p, g->rb_right);
                close();
            }
            let initial_parent = fold(mirrored_parent_word(p, g), { bits: at(statement(0).entry, p->__rb_parent_color) });
            let initial_grandparent = fold(mirrored_parent_word(g, 0), { bits: at(statement(0).entry, g->__rb_parent_color) });
            step(); step(); step(); step();
            unfold(initial_grandparent);
            unfold(initial_parent);
            have p->__rb_parent_color == address(g) + (p->__rb_parent_color & 1) by {
                rewrite(p->__rb_parent_color, at(statement(0).entry, p->__rb_parent_color));
                close();
            }
            have (p->__rb_parent_color & 1) == color_bit(Color::Red) by {
                rewrite(p->__rb_parent_color, at(statement(0).entry, p->__rb_parent_color));
                close();
            }
            unfold(n_right); unfold(n_left);
            have node->rb_right == 0 by { close(); }
            have node->rb_left == 0 by { close(); }
            let n_right = fold(sized_at(node->rb_right), { model: SizedTree::Empty });
            let n_left = fold(sized_at(node->rb_left), { model: SizedTree::Empty });
            let focus = fold(sized_at(node), { model: SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), metadata: n_size, right: n_right, left: n_left });
            have p->rb_left == node by { close(); }
            have p->rb_right != p by {
                close();
            }
            have p->rb_left != p by {
                close();
            }
            let parent_tree = fold(sized_at(p), { model: SizedTree::Node(p, g, Color::Red, 2, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty), metadata: p_size, right: p_right, left: focus });
            have sized_parent_is(SizedTree::Node(p, g, Color::Red, 2, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty), g) == 1 by {
                reveal(sized_parent_is(SizedTree::Node(p, g, Color::Red, 2, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty), g));
                close();
            }
            reveal(sized_value(SizedTree::Empty));
            reveal(sized_value(SizedTree::Node(p, g, Color::Red, 2, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)));
            have 3 == 1 + to_integer(sized_value(SizedTree::Empty)) + to_integer(sized_value(SizedTree::Node(p, g, Color::Red, 2, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty))) by {
                rewrite(sized_value(SizedTree::Empty), 0);
                rewrite(sized_value(SizedTree::Node(p, g, Color::Red, 2, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)), 2);
                close();
            }
            let tree = fold(sized_at(g), { model: old(state.model), metadata: g_size, right: parent_tree, left: g_left });
            let state = fold(sized_insert_mirrored_double_at(node, root), { phase: SizedInsertMirroredDoublePhase::Before(g, p), model: old(state.model), tree: tree });
            step_until(loop(0).entry);
            loop {
                owns state: sized_insert_mirrored_double_at(node, root);
                decreases 0;
                invariant node == old(node);
                invariant parent == p;
                invariant g == old(root->rb_node);
                invariant p == old(g->rb_right);
                invariant state.phase == SizedInsertMirroredDoublePhase::Before(g, p);
                invariant old(state.phase) == SizedInsertMirroredDoublePhase::Before(g, p);
                invariant state.model == sized_mirrored_double_before(g, p, node);
                initialize by close();
                maintain by {
                    let { tree: loop_tree } = unfold(state);
                    reveal(sized_mirrored_double_before(g, p, node));
                    have loop_tree.model == SizedTree::Node(g, 0, Color::Black, 3, SizedTree::Empty, SizedTree::Node(p, g, Color::Red, 2, SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Empty)) by {
                        rewrite(loop_tree.model, sized_mirrored_double_before(g, p, node));
                        reveal(sized_mirrored_double_before(g, p, node)); close();
                    }
                    let { metadata: g_size, right: parent_tree, left: g_left } = unfold(loop_tree);
                    let { metadata: p_size, right: p_right, left: focus } = unfold(parent_tree);
                    unfold(g_left); unfold(p_right);
                    have g->rb_left == 0 by close();
                    let kept_grandparent_left = fold(mirrored_link(&g->rb_left), { child: g->rb_left });
                    have p->rb_right == 0 by close();
                    let kept_parent_right = fold(mirrored_link(&p->rb_right), { child: p->rb_right });
                    let { metadata: n_size, right: n_right, left: n_left } = unfold(focus);
                    have p->rb_left == old(node) by close();
                    have p->rb_left == node by {
                        rewrite(node, old(node));
                        close();
                    }
                    let kept_parent_initial_left = fold(mirrored_link(&p->rb_left), { child: node });
                    let focus = fold(sized_at(node), { model: SizedTree::Node(node, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), metadata: n_size, right: n_right, left: n_left });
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
                    let kept_grandparent_word = fold(mirrored_parent_word(g, 0), { bits: 1u64 });
                    step(); step(); step(); step(); step(); step();
                    have gparent == g by close();
                    step();
                    have gparent == g by { close(); }
                    have parent == p by { close(); }
                    step(); step(); step(); step();
                    unfold(kept_parent_initial_left);
                    have p->rb_left == node by close();
                    have parent->rb_left == node by {
                        rewrite(parent, p);
                        close();
                    }
                    let before_parent_child_read = statement(1).statement(4).statement(11).entry;
                    step(); // Assign the left child of the parent to tmp.
                    have tmp == at(before_parent_child_read, parent->rb_left) by close();
                    have tmp == node by deduce(
                        tmp == at(before_parent_child_read, parent->rb_left),
                        at(before_parent_child_read, parent->rb_left) == node
                    );
                    step();
                    let { metadata: n_size, right: n_right, left: n_left } = unfold(focus);
                    unfold(n_right); unfold(n_left);
                    have node->rb_left == 0 by { close(); }
                    have gparent->rb_right == parent by { close(); }
                    have separate(memory(node->rb_left), memory(parent->rb_left));
                    have separate(memory(node->rb_left), memory(node->rb_right));
                    have separate(memory(node->rb_left), memory(parent->__rb_parent_color));
                    have separate(memory(node->__rb_parent_color), memory(parent->rb_left));
                    have separate(memory(node->__rb_parent_color), memory(node->rb_right));
                    have separate(memory(node->__rb_parent_color), memory(parent->__rb_parent_color));
                    have ((node->__rb_parent_color & ~3) as (struct rb_node *)) == p by { close(); }
                    have node->rb_right == 0 by close();
                    let before_tmp_read = statement(1).statement(4).statement(12).statement(0).entry;
                    step();
                    have tmp == at(before_tmp_read, node->rb_right) by close();
                    have tmp == 0 by deduce(tmp == at(before_tmp_read, node->rb_right), at(before_tmp_read, node->rb_right) == 0);
                    have load<Pointer>(&node->__rb_parent_color) == at(before_tmp_read, load<Pointer>(&node->__rb_parent_color)) by close();
                    have ((node->__rb_parent_color & ~3) as (struct rb_node *)) == p by { close(); }
                    let saved_parent = fold(mirrored_parent_word(node, p), { bits: node->__rb_parent_color });
                    let kept_node_left = fold(mirrored_link(&node->rb_left), { child: node->rb_left });
                    step();
                    have parent->rb_left == 0 by close();
                    let kept_parent_left = fold(mirrored_link(&parent->rb_left), { child: parent->rb_left });
                    step();
                    have node->rb_right == parent by { close(); }
                    have separate(memory(node->rb_right), memory(parent->__rb_parent_color));
                    step(); step(); step();
                    have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == node by {
                        close();
                    }
                    let written_parent = fold(mirrored_parent_word(parent, node), { bits: parent->__rb_parent_color });
                    unfold(saved_parent);
                    have ((node->__rb_parent_color & ~3) as (struct rb_node *)) == p by { close(); }
                    have at(statement(1).statement(4).statement(12).statement(2).entry, parent) == p by { close(); }
                    have p->rb_left == parent->rb_left by { close(); }
                    unfold(kept_parent_left);
                    have parent->rb_left == 0 by close();
                    have p->rb_left == 0 by { close(); }
                    unfold(kept_parent_right);
                    have p->rb_right == 0 by close();
                    let p_right = fold(sized_at(p->rb_right), { model: SizedTree::Empty });
                    let p_left = fold(sized_at(0), { model: SizedTree::Empty });
                    have at(statement(1).statement(0).entry, old(root->rb_node)->rb_right) == parent by { close(); }
                    unfold(written_parent);
                    have parent->__rb_parent_color == address(node) by {
                        have parent == p by close();
                        have p->__rb_parent_color == address(node) by close();
                        rewrite(parent, p);
                        close();
                    }
                    have p->__rb_parent_color == address(node) by {
                        deduce(parent == p, parent->__rb_parent_color == address(node));
                    }
                    have (address(node) & 7) == 0 by { close(); }
                    have (p->__rb_parent_color & 1) == 0 by {
                        rewrite(p->__rb_parent_color, address(node)); deduce(aligned(node, 8));
                    }
                    have p->__rb_parent_color == address(node) + (p->__rb_parent_color & 1) by {
                        rewrite((p->__rb_parent_color & 1), 0);
                        rewrite(p->__rb_parent_color, address(node)); close();
                    }
                    have ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == node by close();
                    have ((p->__rb_parent_color & ~3) as (struct rb_node *)) == node by {
                        rewrite(p, parent);
                        close();
                    }
                    let demoted = fold(sized_recompute_at(p), { model: SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty), metadata: p_size, right: p_right, left: p_left });
                    unfold(kept_node_left);
                    have node->rb_left == 0 by close();
                    let other = fold(sized_at(0), { model: SizedTree::Empty });
                    have sized_parent_is(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty), node) == 1 by { reveal(sized_parent_is(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty), node)); close(); }
                    have sized_parent_is(SizedTree::Empty, node) == 1 by { reveal(sized_parent_is(SizedTree::Empty, node)); close(); }
                    reveal(sized_value(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)));
                    reveal(sized_right(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)));
                    reveal(sized_left(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)));
                    reveal(sized_value(SizedTree::Empty));
                    have to_integer(sized_value(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty))) == 2 + to_integer(sized_value(sized_left(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)))) + to_integer(sized_value(sized_right(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)))) + to_integer(sized_value(SizedTree::Empty)) by {
                        rewrite(sized_right(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_left(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Node(p, node, Color::Red, 2, SizedTree::Empty, SizedTree::Empty)), 2);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    have node->rb_right == p by { close(); }
                    have node->__rb_parent_color == at(statement(1).statement(4).statement(12).statement(1).entry, node->__rb_parent_color) by { close(); }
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
                    let { metadata: kept_metadata, right: kept_empty_right, left: kept_empty_left } = unfold(p_leaf);
                    have node->rb_right == p by { close(); }
                    let p_leaf = fold(sized_at(node->rb_right), {
                        model: SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty),
                        metadata: kept_metadata, right: kept_empty_right, left: kept_empty_left
                    });
                    have separate(memory(g->__rb_parent_color), memory(node->rb_right));
                    let kept_right = fold(mirrored_link(&node->rb_right), { child: p });
                    step(); step(); step();
                    have gparent->rb_right == 0 by { close(); }
                    have separate(memory(gparent->rb_right), memory(node->rb_left));
                    step(); step(); step();
                    have separate(statement(1).statement(4).statement(14).footprint, memory(gparent->rb_right)) by { close(); }
                    have gparent->rb_right == at(statement(1).statement(4).statement(14).entry, gparent->rb_right) by { close(); }
                    have gparent->rb_right == 0 by { close(); }
                    unfold(kept_grandparent_word);
                    have g->__rb_parent_color == 1 by close();
                    let { metadata: p_size, right: p_empty_right, left: p_empty_left } = unfold(p_leaf);
                    unfold(p_size); unfold(n_size);
                    have separate(memory(g->__rb_parent_color), memory(p->__rb_parent_color)) by { close(); }
                    have separate(memory(g->__rb_parent_color), memory(p->rb_right)) by { close(); }
                    have separate(memory(g->__rb_parent_color), memory(p->rb_left)) by { close(); }
                    have separate(memory(g->__rb_parent_color), memory((p as (uint8 *) as (struct sized_node *))->size)) by { close(); }
                    have separate(memory(g->__rb_parent_color), memory(node->__rb_parent_color)) by { close(); }
                    have separate(memory(g->__rb_parent_color), memory(node->rb_right)) by { close(); }
                    have separate(memory(g->__rb_parent_color), memory(node->rb_left)) by { close(); }
                    have separate(memory(g->__rb_parent_color), memory((node as (uint8 *) as (struct sized_node *))->size)) by { close(); }
                    have separate(memory(g->__rb_parent_color), memory(g->rb_right)) by { close(); }
                    have at(statement(1).statement(0).entry, old(root->rb_node)->__rb_parent_color == 1) by { close(); }
                    have old(root->rb_node)->__rb_parent_color == 1 by {
                        rewrite(old(root->rb_node), g);
                        close();
                    }
                    let p_size = fold(size_metadata(p), { value: 1 });
                    let n_size = fold(size_metadata(node), { value: 2 });
                    let p_leaf = fold(sized_at(p), { model: SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), metadata: p_size, right: p_empty_right, left: p_empty_left });
                    have gparent == g by { close(); }
                    have gparent->__rb_parent_color == 1 by { close(); }
                    have separate(memory(gparent->rb_right), memory(gparent->__rb_parent_color));
                    have separate(memory(gparent->rb_right), memory(node->__rb_parent_color));
                    have separate(memory(gparent->rb_right), memory(root->rb_node));
                    have gparent != 0 by { close(); }
                    have parent != 0 by { deduce(parent == node, node != 0); }
                    have aligned(parent, 8) by {
                        rewrite(parent, node); close();
                    }
                    let kept_right_child = fold(mirrored_link(&g->rb_right), { child: g->rb_right });
                    let kept_left_child = fold(mirrored_link(&node->rb_left), { child: g });
                    step();
                    unfold(kept_left_child);
                    unfold(kept_right_child);
                    have gparent == g by close();
                    have g->rb_right == 0 by { close(); }
                    let g_right = fold(sized_at(0), { model: SizedTree::Empty });
                    unfold(kept_grandparent_left);
                    have g->rb_left == 0 by close();
                    have old(root->rb_node)->rb_left == 0 by {
                        rewrite(old(root->rb_node), g);
                        close();
                    }
                    have g->rb_left == 0 by { close(); }
                    let g_left = fold(sized_at(0), { model: SizedTree::Empty });
                    let demoted = fold(sized_recompute_at(g), {
                        model: SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty),
                        metadata: g_size, right: g_right, left: g_left
                    });
                    unfold(kept_right);
                    have parent->rb_left == gparent by { close(); }
                    have node->rb_left == g by {
                        rewrite(node, parent);
                        rewrite(g, gparent);
                        close();
                    }
                    have parent == node by { close(); }
                    have parent->__rb_parent_color == at(statement(1).statement(4).statement(16).entry, gparent->__rb_parent_color) by { close(); }
                    have parent->__rb_parent_color == 1 by { close(); }
                    have node->__rb_parent_color == 1 by {
                        rewrite(node, parent);
                        close();
                    }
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
                        model: SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)),
                        metadata: n_size, other: p_leaf, demoted: demoted
                    });
                    reveal(sized_left(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))));
                    reveal(sized_right(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)));
                    reveal(sized_left(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)));
                    reveal(sized_value(SizedTree::Empty));
                    have 0 <= sized_value(sized_right(sized_left(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))))) by {
                        rewrite(sized_left(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty));
                        rewrite(sized_right(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    have 0 <= sized_value(sized_left(sized_left(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))))) by {
                        rewrite(sized_left(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty));
                        rewrite(sized_left(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    have sized_value(sized_left(sized_left(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))))) <= 2147483646 by {
                        rewrite(sized_left(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty));
                        rewrite(sized_left(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    have sized_value(sized_right(sized_left(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))))) <= 2147483646 - sized_value(sized_left(sized_left(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))))) by {
                        rewrite(sized_left(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))), SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty));
                        rewrite(sized_right(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_left(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty);
                        rewrite(sized_value(SizedTree::Empty), 0); close();
                    }
                    let kept_root = fold(sized_rotation_saved_link(&root->rb_node), { child: node });
                    let { checked: second } = step(RotateTreeLeft, { tree: second_rotated });
                    unfold(kept_root);
                    have sized_shape(second.model) == sized_mirrored_double_after(g, p, node) by {
                        rewrite(sized_shape(second.model), sized_shape(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))));
                        reveal(sized_shape(SizedTree::Node(node, 0, Color::Black, 2, SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))));
                        reveal(sized_shape(SizedTree::Node(p, node, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)));
                        reveal(sized_shape(SizedTree::Node(g, node, Color::Red, 3, SizedTree::Empty, SizedTree::Empty)));
                        reveal(sized_shape(SizedTree::Empty));
                        reveal(sized_mirrored_double_after(g, p, node)); close();
                    }
                    let state = fold(sized_insert_mirrored_double_at(node, root), {
                        phase: SizedInsertMirroredDoublePhase::After(g, p), model: second.model,
                        tree: second
                    });
                    have state.phase == sized_mirrored_double_finish(old(state.phase)) by {
                        reveal(sized_mirrored_double_finish(SizedInsertMirroredDoublePhase::Before(g, p))); close();
                    }
                    have sized_shape(state.model) == sized_mirrored_double_expected(old(state.phase), node) by {
                        rewrite(old(state.phase), SizedInsertMirroredDoublePhase::Before(g, p));
                        reveal(sized_mirrored_double_expected(SizedInsertMirroredDoublePhase::Before(g, p), node)); close();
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
    owns state: sized_insert_mirrored_double_at(node, root);
    requires sized_mirrored_double_pending(state.phase) == 1;
    ensures state.phase == sized_mirrored_double_finish(old(state.phase));
    ensures sized_shape(state.model) == sized_mirrored_double_expected(old(state.phase), node);
} by {
    step(insert::__rb_insert, { state: state });
}

void insert::rb_insert_augmented(struct rb_node* node, struct rb_root* root,
                         const struct rb_augment_callbacks* augment) {
    views augment->rotate;
    requires RotateTreeLeft(augment->rotate);
    requires RotateTreeRight(augment->rotate);
    owns state: sized_insert_mirrored_double_at(node, root);
    requires sized_mirrored_double_pending(state.phase) == 1;
    ensures state.phase == sized_mirrored_double_finish(old(state.phase));
    ensures sized_shape(state.model) == sized_mirrored_double_expected(old(state.phase), node);
} by {
    have separate(state, memory(augment->rotate)) by close();
    step(insert::__rb_insert_augmented, { state: state });
}
