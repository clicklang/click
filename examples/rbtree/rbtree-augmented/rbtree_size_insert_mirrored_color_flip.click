// A mirrored color flip continues at the root; termination follows owned ancestor depth.
verifying "rb_insert_augmented.c";
verifying "rbtree_size_compute.c";
verifying "rbtree_size_copy.c";
import "rbtree_size_context_flip_frames.click";

spec enum SizedMirroredFlipPhase {
    Before(struct rb_node*, struct rb_node*, struct rb_node*),
    After(struct rb_node*, struct rb_node*, struct rb_node*),
    Done(struct rb_node*, struct rb_node*, struct rb_node*),
}
function sized_mirrored_flip_pending(phase: SizedMirroredFlipPhase) -> int32 {
    match phase {
        SizedMirroredFlipPhase::Before(g, p, u) => 1,
        SizedMirroredFlipPhase::After(g, p, u) => 0,
        SizedMirroredFlipPhase::Done(g, p, u) => 0,
    }
}
function sized_mirrored_flip_running(phase: SizedMirroredFlipPhase) -> int32 {
    match phase {
        SizedMirroredFlipPhase::Before(g, p, u) => 1,
        SizedMirroredFlipPhase::After(g, p, u) => 1,
        SizedMirroredFlipPhase::Done(g, p, u) => 0,
    }
}
function sized_mirrored_flip_finish(phase: SizedMirroredFlipPhase) -> SizedMirroredFlipPhase {
    match phase {
        SizedMirroredFlipPhase::Before(g, p, u) => SizedMirroredFlipPhase::Done(g, p, u),
        SizedMirroredFlipPhase::After(g, p, u) => SizedMirroredFlipPhase::Done(g, p, u),
        SizedMirroredFlipPhase::Done(g, p, u) => SizedMirroredFlipPhase::Done(g, p, u),
    }
}
function sized_mirrored_flip_focus(phase: SizedMirroredFlipPhase, n: struct rb_node*) -> struct rb_node* {
    match phase {
        SizedMirroredFlipPhase::Before(g, p, u) => n,
        SizedMirroredFlipPhase::After(g, p, u) => g,
        SizedMirroredFlipPhase::Done(g, p, u) => g,
    }
}
function sized_mirrored_flip_parent(phase: SizedMirroredFlipPhase) -> struct rb_node* {
    match phase {
        SizedMirroredFlipPhase::Before(g, p, u) => p,
        SizedMirroredFlipPhase::After(g, p, u) => 0,
        SizedMirroredFlipPhase::Done(g, p, u) => 0,
    }
}
resource sized_mirrored_flip_at(n: struct rb_node*, root: struct rb_root*) {
    field phase: SizedMirroredFlipPhase;
    field model: SizedTree;
    field context: SizedContext;
    match phase {
        SizedMirroredFlipPhase::Before(g, p, u) => {
            owns root->rb_node;
            owns focus: sized_at(n);
            owns path: sized_context_at(n, g, 0, 1);
            fact root->rb_node == g;
            fact focus.model == model;
            fact path.model == context;
            fact model == SizedTree::Node(n, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty);
            fact context == SizedContext::Right(p, g, Color::Red, 2, SizedTree::Empty, SizedContext::Right(g, 0, Color::Black, 4, SizedTree::Node(u, g, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedContext::Top));
        },
        SizedMirroredFlipPhase::After(g, p, u) => {
            owns root->rb_node;
            owns focus: sized_at(g);
            owns path: sized_context_at(g, g, 0, 4);
            fact root->rb_node == g;
            fact focus.model == model;
            fact path.model == context;
            fact context == SizedContext::Top;
            fact model == SizedTree::Node(g, 0, Color::Red, 4, SizedTree::Node(u, g, Color::Black, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, g, Color::Black, 2, SizedTree::Empty, SizedTree::Node(n, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)));
        },
        SizedMirroredFlipPhase::Done(g, p, u) => {
            owns root->rb_node;
            owns focus: sized_at(g);
            owns path: sized_context_at(g, g, 0, 4);
            fact root->rb_node == g;
            fact focus.model == model;
            fact path.model == context;
            fact context == SizedContext::Top;
            fact model == SizedTree::Node(g, 0, Color::Black, 4, SizedTree::Node(u, g, Color::Black, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(p, g, Color::Black, 2, SizedTree::Empty, SizedTree::Node(n, p, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)));
        },
    }
}
void __rb_insert(struct rb_node* node, struct rb_root* root,
                  void (*augment_rotate)(struct rb_node*, struct rb_node*)) {
    owns state: sized_mirrored_flip_at(node, root);
    requires sized_mirrored_flip_pending(state.phase) == 1;
    ensures state.phase == sized_mirrored_flip_finish(old(state.phase));
} by {
    match state.phase {
        SizedMirroredFlipPhase::After(g, p, u) => {
            have sized_mirrored_flip_pending(state.phase) != 1 by {
                rewrite(state.phase, SizedMirroredFlipPhase::After(g, p, u));
                reveal(sized_mirrored_flip_pending(SizedMirroredFlipPhase::After(g, p, u))); close();
            }
            close();
        },
        SizedMirroredFlipPhase::Done(g, p, u) => {
            have sized_mirrored_flip_pending(state.phase) != 1 by {
                rewrite(state.phase, SizedMirroredFlipPhase::Done(g, p, u));
                reveal(sized_mirrored_flip_pending(SizedMirroredFlipPhase::Done(g, p, u))); close();
            }
            close();
        },
        SizedMirroredFlipPhase::Before(g, p, u) => {
            let { focus: focus, path: path } = unfold(state);
            let { metadata: n_size, right: n_left, left: n_right } = unfold(focus);
            reveal(color_bit(Color::Red));
            have node->__rb_parent_color == address(p) by {
                rewrite(node->__rb_parent_color, address(p) + (node->__rb_parent_color & 1));
                rewrite((node->__rb_parent_color & 1), color_bit(Color::Red));
                rewrite(color_bit(Color::Red), 0); close();
            }
            have ((load<uint64>(node) & ~3) as (struct rb_node *)) == p by close();
            step(); step(); step(); step();
            have ((load<uint64>(node) & ~3) as (struct rb_node *)) == p by close();
            let focus = fold(sized_at(node), { model: old(state.model), metadata: n_size, right: n_left, left: n_right });
            let state = fold(sized_mirrored_flip_at(node,root), { phase: SizedMirroredFlipPhase::Before(g, p, u), model: old(state.model), context: old(state.context), focus: focus, path: path });
            step();
            loop {
                owns state: sized_mirrored_flip_at(old(node),root);
                decreases sized_context_depth(state.context);
                invariant sized_mirrored_flip_running(state.phase) == 1;
                invariant sized_mirrored_flip_finish(state.phase) == sized_mirrored_flip_finish(old(state.phase));
                invariant old(state.phase) == SizedMirroredFlipPhase::Before(g, p, u);
                invariant node == sized_mirrored_flip_focus(state.phase, old(node));
                invariant parent == sized_mirrored_flip_parent(state.phase);
                initialize by close();
                maintain by {
                    let iteration = statement(1).statement(0).entry;
                    match state.phase {
                        SizedMirroredFlipPhase::Done(x, y, z) => {
                            have not (sized_mirrored_flip_running(state.phase) == 1) by {
                                rewrite(state.phase, SizedMirroredFlipPhase::Done(x, y, z));
                                reveal(sized_mirrored_flip_running(SizedMirroredFlipPhase::Done(x, y, z))); close();
                            }
                            close();
                        },
                        SizedMirroredFlipPhase::After(x, y, z) => {
                            have parent == 0 by {
                                rewrite(parent, sized_mirrored_flip_parent(state.phase));
                                rewrite(state.phase, SizedMirroredFlipPhase::After(x, y, z));
                                reveal(sized_mirrored_flip_parent(SizedMirroredFlipPhase::After(x, y, z))); close();
                            }
                            have node == x by {
                                rewrite(node, sized_mirrored_flip_focus(state.phase,old(node)));
                                rewrite(state.phase, SizedMirroredFlipPhase::After(x, y, z));
                                reveal(sized_mirrored_flip_focus(SizedMirroredFlipPhase::After(x, y, z),old(node))); close();
                            }
                            reveal(sized_mirrored_flip_finish(SizedMirroredFlipPhase::After(x, y, z)));
                            have SizedMirroredFlipPhase::Done(x, y, z) == sized_mirrored_flip_finish(old(state.phase)) by {
                                rewrite(SizedMirroredFlipPhase::Done(x, y, z), sized_mirrored_flip_finish(SizedMirroredFlipPhase::After(x, y, z)));
                                rewrite(SizedMirroredFlipPhase::After(x, y, z), state.phase); close();
                            }
                            let { focus: focus, path: path } = unfold(state);
                            let { metadata: g_size, right: p_tree, left: u_tree } = unfold(focus);
                            let root_link = fold(sized_flip_root_link(root), { top: x });
                            step(); step();
                            unfold(root_link);
                            have (x->__rb_parent_color & 1) == color_bit(Color::Black) by { reveal(color_bit(Color::Black)); close(); }
                            let focus = fold(sized_at(x), { model: SizedTree::Node(x, 0, Color::Black, 4, SizedTree::Node(z, x, Color::Black, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(y, x, Color::Black, 2, SizedTree::Empty, SizedTree::Node(old(node), y, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))), metadata: g_size, right: p_tree, left: u_tree });
                            let state = fold(sized_mirrored_flip_at(old(node),root), { phase: SizedMirroredFlipPhase::Done(x, y, z), model: SizedTree::Node(x, 0, Color::Black, 4, SizedTree::Node(z, x, Color::Black, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(y, x, Color::Black, 2, SizedTree::Empty, SizedTree::Node(old(node), y, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))), context: SizedContext::Top, focus: focus, path: path });
                            have state.phase == sized_mirrored_flip_finish(old(state.phase)) by {
                                rewrite(state.phase, SizedMirroredFlipPhase::Done(x, y, z));
                                close();
                            }
                            step();
                        },
                        SizedMirroredFlipPhase::Before(x, y, z) => {
                            have parent == y by {
                                rewrite(parent, sized_mirrored_flip_parent(state.phase));
                                rewrite(state.phase, SizedMirroredFlipPhase::Before(x, y, z));
                                reveal(sized_mirrored_flip_parent(SizedMirroredFlipPhase::Before(x, y, z))); close();
                            }
                            have node == old(node) by {
                                rewrite(node, sized_mirrored_flip_focus(state.phase,old(node)));
                                rewrite(state.phase, SizedMirroredFlipPhase::Before(x, y, z));
                                reveal(sized_mirrored_flip_focus(SizedMirroredFlipPhase::Before(x, y, z),old(node))); close();
                            }
                            let { focus: focus, path: path } = unfold(state);
                            let { metadata: p_size, sibling: p_right, up: g_path } = unfold(path);
                            let { metadata: g_size, sibling: u_tree, up: top } = unfold(g_path);
                            let { metadata: u_size, right: u_left, left: u_right } = unfold(u_tree);
                            unfold(u_left); unfold(u_right); unfold(p_right);
                            reveal(color_bit(Color::Red)); reveal(color_bit(Color::Black));
                            have y->__rb_parent_color == address(x) by {
                                rewrite(y->__rb_parent_color, address(x) + (y->__rb_parent_color & 1));
                                rewrite((y->__rb_parent_color & 1), color_bit(Color::Red));
                                rewrite(color_bit(Color::Red), 0); close();
                            }
                            step(); step(); step(); step(); step(); step();
                            have gparent == x by close();
                            step(); step();
                            step();
                            have tmp == z by { close(); }
                            have gparent == x by { close(); }
                            have aligned(gparent, 8) by close();
                            have (address(gparent) | 1) == address(gparent) + 1 by {
                                have (address(gparent) & 1u64) == 0u64 by deduce(aligned(gparent, 8));
                                apply(click::integer::uint64_or_disjoint(address(gparent), 1u64));
                            }
                            have parent == y by { close(); }
                            step_until(call(rb_set_parent_color, 7).entry);
                            let links = fold(sized_context_flip_links(root, x, y, z), {
                                top: x, xl: z, xr: y,
                                yl: 0u64 as (struct rb_node*), yr: old(node), zl: 0u64 as (struct rb_node*), zr: 0u64 as (struct rb_node*)
                            });
                            let parent_word = fold(sized_context_flip_parent_word(x), {
                                up: 0u64 as (struct rb_node*), word: x->__rb_parent_color
                            });
                            step();
                            let uncle_word = fold(sized_context_flip_black_word(tmp, gparent), {
                                word: tmp->__rb_parent_color
                            });
                            step_until(call(rb_set_parent_color, 8).entry);
                            step();
                            have parent->__rb_parent_color == (address(gparent) | 1u64) by close();
                            have (parent->__rb_parent_color & 1u64) == 1u64 by {
                                rewrite(parent->__rb_parent_color, address(gparent) | 1u64);
                                have ((address(gparent) | 1u64) & 1u64) == 1u64 by close();
                                close();
                            }
                            have parent->__rb_parent_color == address(gparent) + (parent->__rb_parent_color & 1u64) by {
                                rewrite(parent->__rb_parent_color, address(gparent) | 1u64);
                                rewrite((address(gparent) | 1u64), address(gparent) + 1u64);
                                close();
                            }
                            let black_parent_word = fold(sized_context_flip_black_word(parent, gparent), {
                                word: parent->__rb_parent_color
                            });
                            unfold(parent_word);
                            have ((x->__rb_parent_color & ~3) as (struct rb_node *)) == 0 by close();
                            step_until(call(rb_set_parent_color, 9).entry);
                            have parent == 0 by close();
                            step();
                            unfold(uncle_word);
                            unfold(black_parent_word);
                            unfold(links);
                            let u_left = fold(sized_at(0), { model: SizedTree::Empty });
                            let u_right = fold(sized_at(0), { model: SizedTree::Empty });
                            let p_right = fold(sized_at(0), { model: SizedTree::Empty });
                            let u_tree = fold(sized_at(z), { model: SizedTree::Node(z, x, Color::Black, 1, SizedTree::Empty, SizedTree::Empty), metadata: u_size, right: u_left, left: u_right });
                            have sized_parent_is(focus.model,y) == 1 by {
                                rewrite(focus.model, SizedTree::Node(old(node), y, Color::Red, 1, SizedTree::Empty, SizedTree::Empty));
                                reveal(sized_parent_is(SizedTree::Node(old(node), y, Color::Red, 1, SizedTree::Empty, SizedTree::Empty),y)); close();
                            }
                            reveal(sized_parent_is(SizedTree::Empty,y));
                            reveal(sized_value(SizedTree::Empty));
                            reveal(sized_value(SizedTree::Node(old(node), y, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)));
                            have to_integer(2) == 1 + to_integer(sized_value(SizedTree::Empty)) + to_integer(sized_value(SizedTree::Node(old(node), y, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))) by {
                                rewrite(sized_value(SizedTree::Node(old(node), y, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)), 1);
                                rewrite(sized_value(SizedTree::Empty), 0); close();
                            }
                            let p_tree = fold(sized_at(y), { model: SizedTree::Node(y, x, Color::Black, 2, SizedTree::Empty, SizedTree::Node(old(node), y, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)), metadata: p_size, right: focus, left: p_right });
                            have sized_parent_is(p_tree.model,x) == 1 by {
                                rewrite(p_tree.model, SizedTree::Node(y, x, Color::Black, 2, SizedTree::Empty, SizedTree::Node(old(node), y, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)));
                                reveal(sized_parent_is(SizedTree::Node(y, x, Color::Black, 2, SizedTree::Empty, SizedTree::Node(old(node), y, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)),x)); close();
                            }
                            have sized_parent_is(u_tree.model,x) == 1 by {
                                rewrite(u_tree.model, SizedTree::Node(z, x, Color::Black, 1, SizedTree::Empty, SizedTree::Empty));
                                reveal(sized_parent_is(SizedTree::Node(z, x, Color::Black, 1, SizedTree::Empty, SizedTree::Empty),x)); close();
                            }
                            reveal(sized_value(SizedTree::Node(y, x, Color::Black, 2, SizedTree::Empty, SizedTree::Node(old(node), y, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))));
                            reveal(sized_value(SizedTree::Node(z, x, Color::Black, 1, SizedTree::Empty, SizedTree::Empty)));
                            have to_integer(4) == 1 + to_integer(sized_value(SizedTree::Node(z, x, Color::Black, 1, SizedTree::Empty, SizedTree::Empty))) + to_integer(sized_value(SizedTree::Node(y, x, Color::Black, 2, SizedTree::Empty, SizedTree::Node(old(node), y, Color::Red, 1, SizedTree::Empty, SizedTree::Empty)))) by {
                                rewrite(sized_value(SizedTree::Node(y, x, Color::Black, 2, SizedTree::Empty, SizedTree::Node(old(node), y, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))), 2);
                                rewrite(sized_value(SizedTree::Node(z, x, Color::Black, 1, SizedTree::Empty, SizedTree::Empty)), 1); close();
                            }
                            let focus = fold(sized_at(x), { model: SizedTree::Node(x, 0, Color::Red, 4, SizedTree::Node(z, x, Color::Black, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(y, x, Color::Black, 2, SizedTree::Empty, SizedTree::Node(old(node), y, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))), metadata: g_size, right: p_tree, left: u_tree });
                            let state = fold(sized_mirrored_flip_at(old(node),root), { phase: SizedMirroredFlipPhase::After(x, y, z), model: SizedTree::Node(x, 0, Color::Red, 4, SizedTree::Node(z, x, Color::Black, 1, SizedTree::Empty, SizedTree::Empty), SizedTree::Node(y, x, Color::Black, 2, SizedTree::Empty, SizedTree::Node(old(node), y, Color::Red, 1, SizedTree::Empty, SizedTree::Empty))), context: SizedContext::Top, focus: focus, path: top });
                            reveal(sized_context_depth(SizedContext::Top));
                            have 0 <= sized_context_depth(state.context) by close();
                            have sized_context_depth(state.context) < sized_context_depth(at(iteration,state.context)) by {
                                rewrite(state.context, SizedContext::Top);
                                rewrite(at(iteration,state.context), SizedContext::Right(y, x, Color::Red, 2, SizedTree::Empty, SizedContext::Right(x, 0, Color::Black, 4, SizedTree::Node(z, x, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedContext::Top)));
                                reveal(sized_context_depth(SizedContext::Right(y, x, Color::Red, 2, SizedTree::Empty, SizedContext::Right(x, 0, Color::Black, 4, SizedTree::Node(z, x, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedContext::Top))));
                                rewrite(sized_context_depth(SizedContext::Right(y, x, Color::Red, 2, SizedTree::Empty, SizedContext::Right(x, 0, Color::Black, 4, SizedTree::Node(z, x, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedContext::Top))), sized_context_depth(SizedContext::Right(x, 0, Color::Black, 4, SizedTree::Node(z, x, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedContext::Top)) + 1);
                                reveal(sized_context_depth(SizedContext::Right(x, 0, Color::Black, 4, SizedTree::Node(z, x, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedContext::Top)));
                                rewrite(sized_context_depth(SizedContext::Right(x, 0, Color::Black, 4, SizedTree::Node(z, x, Color::Red, 1, SizedTree::Empty, SizedTree::Empty), SizedContext::Top)), sized_context_depth(SizedContext::Top) + 1);
                                reveal(sized_context_depth(SizedContext::Top));
                                rewrite(sized_context_depth(SizedContext::Top), 0);
                                close();
                            }
                            reveal(sized_mirrored_flip_focus(SizedMirroredFlipPhase::After(x, y, z),old(node)));
                            reveal(sized_mirrored_flip_parent(SizedMirroredFlipPhase::After(x, y, z)));
                            reveal(sized_mirrored_flip_finish(SizedMirroredFlipPhase::Before(x, y, z)));
                            have sized_mirrored_flip_finish(state.phase) == sized_mirrored_flip_finish(old(state.phase)) by {
                                rewrite(state.phase, SizedMirroredFlipPhase::After(x, y, z));
                                reveal(sized_mirrored_flip_finish(SizedMirroredFlipPhase::After(x, y, z)));
                                rewrite(sized_mirrored_flip_finish(SizedMirroredFlipPhase::After(x, y, z)), SizedMirroredFlipPhase::Done(x, y, z));
                                rewrite(SizedMirroredFlipPhase::Done(x, y, z), sized_mirrored_flip_finish(SizedMirroredFlipPhase::Before(x, y, z)));
                                rewrite(SizedMirroredFlipPhase::Before(x, y, z), at(iteration,state.phase)); close();
                            }
                            have sized_mirrored_flip_running(state.phase) == 1 by {
                                rewrite(state.phase, SizedMirroredFlipPhase::After(x, y, z));
                                reveal(sized_mirrored_flip_running(SizedMirroredFlipPhase::After(x, y, z))); close();
                            }
                            step();
                        },
                    }
                }
            }
            have sized_mirrored_flip_finish(state.phase) == sized_mirrored_flip_finish(old(state.phase)) by close();
            match state.phase {
                SizedMirroredFlipPhase::Before(x, y, z) => {
                    have sized_mirrored_flip_running(state.phase) == 1 by {
                        rewrite(state.phase, SizedMirroredFlipPhase::Before(x, y, z));
                        reveal(sized_mirrored_flip_running(SizedMirroredFlipPhase::Before(x, y, z)));
                        close();
                    }
                    close();
                },
                SizedMirroredFlipPhase::After(x, y, z) => {
                    have sized_mirrored_flip_running(state.phase) == 1 by {
                        rewrite(state.phase, SizedMirroredFlipPhase::After(x, y, z));
                        reveal(sized_mirrored_flip_running(SizedMirroredFlipPhase::After(x, y, z)));
                        close();
                    }
                    close();
                },
                SizedMirroredFlipPhase::Done(x, y, z) => {
                    have state.phase == sized_mirrored_flip_finish(state.phase) by {
                        rewrite(state.phase, SizedMirroredFlipPhase::Done(x, y, z));
                        reveal(sized_mirrored_flip_finish(SizedMirroredFlipPhase::Done(x, y, z)));
                        close();
                    }
                    have state.phase == sized_mirrored_flip_finish(old(state.phase)) by {
                        rewrite(sized_mirrored_flip_finish(old(state.phase)), sized_mirrored_flip_finish(state.phase));
                        close();
                    }
                },
            }
            step_until(function.exit);
        },
    }
}

void __rb_insert_augmented(struct rb_node* node, struct rb_root* root,
                  void (*augment_rotate)(struct rb_node*, struct rb_node*)) {
    owns state: sized_mirrored_flip_at(node, root);
    requires sized_mirrored_flip_pending(state.phase) == 1;
    ensures state.phase == sized_mirrored_flip_finish(old(state.phase));
} by {
    step(__rb_insert, { state: state });
}

void rb_insert_augmented(struct rb_node* node, struct rb_root* root,
                  const struct rb_augment_callbacks* augment) {
    views augment->rotate;
    owns state: sized_mirrored_flip_at(node, root);
    requires sized_mirrored_flip_pending(state.phase) == 1;
    ensures state.phase == sized_mirrored_flip_finish(old(state.phase));
} by {
    have separate(state, memory(augment->rotate)) by close();
    step(__rb_insert_augmented, { state: state });
}
