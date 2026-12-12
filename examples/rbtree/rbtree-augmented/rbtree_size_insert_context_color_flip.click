// A color flip beneath a black parent retains an arbitrary owned outer context.
verifying "rb_insert_augmented.c" as insert;
verifying "rbtree_size_compute.c";
verifying "rbtree_size_copy.c";
import "rbtree_size_context_flip_frames.click";

spec enum SizedContextFlipPhase {
    Before(struct rb_node*, struct rb_node*, struct rb_node*),
    After(struct rb_node*, struct rb_node*, struct rb_node*),
    Done(struct rb_node*, struct rb_node*, struct rb_node*),
}
function sized_context_flip_pending(phase: SizedContextFlipPhase) -> int32 {
    match phase {
        SizedContextFlipPhase::Before(g, p, u) => 1,
        SizedContextFlipPhase::After(g, p, u) => 0,
        SizedContextFlipPhase::Done(g, p, u) => 0,
    }
}
function sized_context_flip_running(phase: SizedContextFlipPhase) -> int32 {
    match phase {
        SizedContextFlipPhase::Before(g, p, u) => 1,
        SizedContextFlipPhase::After(g, p, u) => 1,
        SizedContextFlipPhase::Done(g, p, u) => 0,
    }
}
function sized_context_flip_finish(phase: SizedContextFlipPhase) -> SizedContextFlipPhase {
    match phase {
        SizedContextFlipPhase::Before(g, p, u) => SizedContextFlipPhase::Done(g, p, u),
        SizedContextFlipPhase::After(g, p, u) => SizedContextFlipPhase::Done(g, p, u),
        SizedContextFlipPhase::Done(g, p, u) => SizedContextFlipPhase::Done(g, p, u),
    }
}
function sized_context_flip_focus(phase: SizedContextFlipPhase, n: struct rb_node*) -> struct rb_node* {
    match phase {
        SizedContextFlipPhase::Before(g, p, u) => n,
        SizedContextFlipPhase::After(g, p, u) => g,
        SizedContextFlipPhase::Done(g, p, u) => g,
    }
}
function sized_context_flip_parent(phase: SizedContextFlipPhase, outer: SizedContext) -> struct rb_node* {
    match phase {
        SizedContextFlipPhase::Before(g, p, u) => p,
        SizedContextFlipPhase::After(g, p, u) => sized_context_parent(outer, 0),
        SizedContextFlipPhase::Done(g, p, u) => sized_context_parent(outer, 0),
    }
}
function sized_context_flip_black(outer: SizedContext) -> int32 {
    match outer {
        SizedContext::Top => 0,
        SizedContext::Left(a, parent, color, value, sibling, up) => color_bit(color),
        SizedContext::Right(a, parent, color, value, sibling, up) => color_bit(color),
    }
}
function sized_context_flip_subtree(phase: SizedContextFlipPhase, n: struct rb_node*, outer: SizedContext, seed: SizedTree, parent_value: int32, grand_value: int32, other: SizedTree, uncle: SizedTree) -> SizedTree {
    match phase {
        SizedContextFlipPhase::Before(g,p,u) => SizedTree::Node(g, sized_context_parent(outer,0), Color::Red, grand_value, SizedTree::Node(p, g, Color::Black, parent_value, seed, other), SizedTree::Node(u, g, Color::Black, sized_value(uncle), sized_left(uncle), sized_right(uncle))),
        SizedContextFlipPhase::After(g,p,u) => SizedTree::Node(g, sized_context_parent(outer,0), Color::Red, grand_value, SizedTree::Node(p, g, Color::Black, parent_value, seed, other), SizedTree::Node(u, g, Color::Black, sized_value(uncle), sized_left(uncle), sized_right(uncle))),
        SizedContextFlipPhase::Done(g,p,u) => SizedTree::Node(g, sized_context_parent(outer,0), Color::Red, grand_value, SizedTree::Node(p, g, Color::Black, parent_value, seed, other), SizedTree::Node(u, g, Color::Black, sized_value(uncle), sized_left(uncle), sized_right(uncle))),
    }
}
resource sized_context_flip_at(n: struct rb_node*, root: struct rb_root*) {
    field phase: SizedContextFlipPhase;
    field model: SizedTree;
    field context: SizedContext;
    field outer: SizedContext;
    field seed: SizedTree;
    field parent_value: int32;
    field grand_value: int32;
    field other: SizedTree;
    field uncle: SizedTree;
    match phase {
        SizedContextFlipPhase::Before(g, p, u) => {
            fact uncle == SizedTree::Node(u, g, Color::Red, sized_value(uncle), sized_left(uncle), sized_right(uncle));
            fact seed == SizedTree::Node(n, p, Color::Red, sized_value(seed), sized_left(seed), sized_right(seed));
            fact sized_context_flip_black(outer) == 1;
            owns root->rb_node;
            owns focus: sized_at(n);
            owns path: sized_context_at(n, root->rb_node, 0, sized_value(seed));
            fact focus.model == model;
            fact path.model == context;
            fact model == seed;
            fact context == SizedContext::Left(p, g, Color::Red, parent_value, other, SizedContext::Left(g, sized_context_parent(outer, 0), Color::Black, grand_value, uncle, outer));
        },
        SizedContextFlipPhase::After(g, p, u) => {
            fact uncle == SizedTree::Node(u, g, Color::Red, sized_value(uncle), sized_left(uncle), sized_right(uncle));
            fact seed == SizedTree::Node(n, p, Color::Red, sized_value(seed), sized_left(seed), sized_right(seed));
            fact sized_context_flip_black(outer) == 1;
            owns root->rb_node;
            owns focus: sized_at(g);
            owns path: sized_context_at(g, root->rb_node, 0, grand_value);
            fact focus.model == model;
            fact path.model == context;
            fact context == outer;
            fact model == SizedTree::Node(g, sized_context_parent(outer, 0), Color::Red, grand_value, SizedTree::Node(p, g, Color::Black, parent_value, seed, other), SizedTree::Node(u, g, Color::Black, sized_value(uncle), sized_left(uncle), sized_right(uncle)));
        },
        SizedContextFlipPhase::Done(g, p, u) => {
            fact uncle == SizedTree::Node(u, g, Color::Red, sized_value(uncle), sized_left(uncle), sized_right(uncle));
            fact seed == SizedTree::Node(n, p, Color::Red, sized_value(seed), sized_left(seed), sized_right(seed));
            fact sized_context_flip_black(outer) == 1;
            owns root->rb_node;
            owns whole: sized_at(root->rb_node);
            fact whole.model == model;
            fact context == SizedContext::Top;
        },
    }
}
// Preserve the typed parent across the read of its packed word.
struct rb_node* insert::rb_parent(struct rb_node* r) {
    consumes word: sized_context_flip_typed_parent_word(r);
    produces kept: sized_context_flip_typed_parent_word(r);
    ensures kept.link == old(word.link);
    ensures kept.word == old(word.word);
    ensures result == old((r->__rb_parent_color & ~3) as (struct rb_node*));
    ensures SizedContextFlipParent::At(result) == old(word.link);
} by {
    match word.link {
        SizedContextFlipParent::At(up) => {
            unfold(word);
            step_until(function.exit);
            let kept = fold(sized_context_flip_typed_parent_word(r), {
                link: SizedContextFlipParent::At(up),
                word: old(word.word)
            });
        },
    }
}

void insert::__rb_insert(struct rb_node* node, struct rb_root* root,
                  void (*augment_rotate)(struct rb_node*, struct rb_node*)) {
    owns state: sized_context_flip_at(node, root);
    requires sized_context_flip_pending(state.phase) == 1;
    ensures state.other == old(state.other);
    ensures state.uncle == old(state.uncle);
    ensures state.seed == old(state.seed);
    ensures state.parent_value == old(state.parent_value);
    ensures state.grand_value == old(state.grand_value);
    ensures state.phase == sized_context_flip_finish(old(state.phase));
    ensures state.model == sized_plug(old(state.outer), sized_context_flip_subtree(sized_context_flip_finish(old(state.phase)), node, old(state.outer), old(state.seed), old(state.parent_value), old(state.grand_value), old(state.other), old(state.uncle)));
} by {
    match state.phase {
        SizedContextFlipPhase::After(g, p, u) => {
            have sized_context_flip_pending(state.phase) != 1 by {
                rewrite(state.phase, SizedContextFlipPhase::After(g, p, u));
                reveal(sized_context_flip_pending(SizedContextFlipPhase::After(g, p, u)));
                rewrite(sized_context_flip_pending(SizedContextFlipPhase::After(g, p, u)), (0 as int32)); close();
            }
            close();
        },
        SizedContextFlipPhase::Done(g, p, u) => {
            have sized_context_flip_pending(state.phase) != 1 by {
                rewrite(state.phase, SizedContextFlipPhase::Done(g, p, u));
                reveal(sized_context_flip_pending(SizedContextFlipPhase::Done(g, p, u)));
                rewrite(sized_context_flip_pending(SizedContextFlipPhase::Done(g, p, u)), (0 as int32)); close();
            }
            close();
        },
        SizedContextFlipPhase::Before(g, p, u) => {
            let { focus: focus, path: path } = unfold(state);
            let { metadata: n_size, left: n_left, right: n_right } = unfold(focus);
            have sized_parent_is(sized_left(old(state.seed)), old(node)) == 1 by close();
            have sized_parent_is(sized_right(old(state.seed)), old(node)) == 1 by close();
            have to_integer(sized_value(old(state.seed))) ==
                1 + to_integer(sized_value(sized_left(old(state.seed)))) +
                    to_integer(sized_value(sized_right(old(state.seed)))) by close();
            reveal(color_bit(Color::Red));
            have node->__rb_parent_color == address(p) by {
                rewrite(node->__rb_parent_color, address(p) + (node->__rb_parent_color & 1));
                rewrite((node->__rb_parent_color & 1), color_bit(Color::Red));
                rewrite(color_bit(Color::Red), 0); close();
            }
            have ((node->__rb_parent_color & ~3) as (struct rb_node *)) == p by { close(); }
            mark m0; step();
            have *((&node->__rb_parent_color) as (int32 **)) == at(m0, *((&node->__rb_parent_color) as (int32 **))) by close();
            have ((node->__rb_parent_color & ~3) as (struct rb_node *)) == p by { close(); }
            mark m1; step();
            have *((&node->__rb_parent_color) as (int32 **)) == at(m1, *((&node->__rb_parent_color) as (int32 **))) by close();
            have ((node->__rb_parent_color & ~3) as (struct rb_node *)) == p by { close(); }
            mark m2; step();
            have *((&node->__rb_parent_color) as (int32 **)) == at(m2, *((&node->__rb_parent_color) as (int32 **))) by close();
            have ((node->__rb_parent_color & ~3) as (struct rb_node *)) == p by { close(); }
            mark m3; step();
            have *((&node->__rb_parent_color) as (int32 **)) == at(m3, *((&node->__rb_parent_color) as (int32 **))) by close();
            have ((node->__rb_parent_color & ~3) as (struct rb_node *)) == p by { close(); }
            let focus = fold(sized_at(node), { model: old(state.model), metadata: n_size, left: n_left, right: n_right });
            let state = fold(sized_context_flip_at(node,root), { phase: SizedContextFlipPhase::Before(g, p, u), model: old(state.model), context: old(state.context), outer: old(state.outer), seed: old(state.seed), parent_value: old(state.parent_value), grand_value: old(state.grand_value), other: old(state.other), uncle: old(state.uncle), focus: focus, path: path });
            step_until(loop(0).entry);
            loop {
                owns state: sized_context_flip_at(old(node),root);
                decreases sized_context_depth(state.context);
                invariant sized_context_flip_running(state.phase) == 1;
                invariant sized_context_flip_finish(state.phase) == sized_context_flip_finish(old(state.phase));
                invariant old(state.phase) == SizedContextFlipPhase::Before(g, p, u);
                invariant state.outer == old(state.outer);
                invariant state.other == old(state.other);
                invariant state.uncle == old(state.uncle);
                invariant state.seed == old(state.seed);
                invariant state.parent_value == old(state.parent_value);
                invariant state.grand_value == old(state.grand_value);
                invariant node == sized_context_flip_focus(state.phase, old(node));
                invariant parent == sized_context_flip_parent(state.phase, state.outer);
                initialize by {
                    reveal(sized_context_flip_running(SizedContextFlipPhase::Before(g, p, u)));
                    reveal(sized_context_flip_focus(SizedContextFlipPhase::Before(g, p, u), old(node)));
                    reveal(sized_context_flip_parent(SizedContextFlipPhase::Before(g, p, u), state.outer));
                    close();
                }
                maintain by {
                    let iteration = statement(1).statement(0).entry;
                    match state.phase {
                        SizedContextFlipPhase::Done(x, y, z) => {
                            have not (sized_context_flip_running(state.phase) == 1) by {
                                rewrite(state.phase, SizedContextFlipPhase::Done(x, y, z));
                                reveal(sized_context_flip_running(SizedContextFlipPhase::Done(x, y, z)));
                                rewrite(sized_context_flip_running(SizedContextFlipPhase::Done(x, y, z)), (0 as int32)); close();
                            }
                            close();
                        },
                        SizedContextFlipPhase::After(x, y, z) => {
                            have parent == sized_context_parent(at(iteration,state.outer),0) by {
                                rewrite(parent, sized_context_flip_parent(state.phase,at(iteration,state.outer)));
                                rewrite(state.phase, SizedContextFlipPhase::After(x,y,z));
                                reveal(sized_context_flip_parent(SizedContextFlipPhase::After(x,y,z),at(iteration,state.outer))); close();
                            }
                            have node == x by {
                                rewrite(node, sized_context_flip_focus(state.phase,old(node)));
                                rewrite(state.phase, SizedContextFlipPhase::After(x,y,z));
                                reveal(sized_context_flip_focus(SizedContextFlipPhase::After(x,y,z),old(node)));
                                rewrite(sized_context_flip_focus(SizedContextFlipPhase::After(x,y,z),old(node)), x); close();
                            }
                            reveal(sized_context_flip_finish(SizedContextFlipPhase::After(x,y,z)));
                            have SizedContextFlipPhase::Done(x,y,z) == sized_context_flip_finish(old(state.phase)) by {
                                rewrite(SizedContextFlipPhase::Done(x,y,z), sized_context_flip_finish(SizedContextFlipPhase::After(x,y,z)));
                                rewrite(SizedContextFlipPhase::After(x,y,z), state.phase); close();
                            }
                            let { focus: focus, path: path, grand_value: cached_total } = unfold(state);
                            match at(iteration,state.outer) {
                                SizedContext::Top => {
                                    have not (sized_context_flip_black(at(iteration,state.outer)) == 1) by {
                                        rewrite(at(iteration,state.outer), SizedContext::Top);
                                        reveal(sized_context_flip_black(SizedContext::Top));
                                        rewrite(sized_context_flip_black(SizedContext::Top), (0 as int32)); close();
                                    }
                                    close();
                                },
                                SizedContext::Left(a, ancestor, shade, value, sibling_model, up_model) => {
                                    reveal(sized_context_parent(SizedContext::Left(a, ancestor, shade, value, sibling_model, up_model),0));
                                    have parent == a by {
                                        rewrite(parent, sized_context_parent(at(iteration,state.outer),0));
                                        rewrite(at(iteration,state.outer), SizedContext::Left(a, ancestor, shade, value, sibling_model, up_model));
                                        rewrite(sized_context_parent(SizedContext::Left(a, ancestor, shade, value, sibling_model, up_model),0), a); close();
                                    }
                                    reveal(sized_context_flip_black(SizedContext::Left(a, ancestor, shade, value, sibling_model, up_model)));
                                    have color_bit(shade) == 1 by {
                                        rewrite(color_bit(shade), sized_context_flip_black(SizedContext::Left(a, ancestor, shade, value, sibling_model, up_model)));
                                        rewrite(SizedContext::Left(a, ancestor, shade, value, sibling_model, up_model), at(iteration,state.outer)); close();
                                    }
                                    let { metadata: a_size, sibling: sibling, up: up } = unfold(path);
                                    have (a->__rb_parent_color & 1) == 1 by {
                                        rewrite((a->__rb_parent_color & 1), color_bit(shade));
                                        rewrite(color_bit(shade), 1); close();
                                    }
                                    step(); step();
                                    let path = fold(sized_context_at(x,root->rb_node,0,cached_total), { model: SizedContext::Left(a, ancestor, shade, value, sibling_model, up_model), metadata: a_size, sibling: sibling, up: up });
                                    step();
                                    have sized_value(focus.model) == old(state.grand_value) by {
                                        rewrite(focus.model, SizedTree::Node(x, sized_context_parent(at(iteration,state.outer), 0), Color::Red, old(state.grand_value), SizedTree::Node(y, x, Color::Black, old(state.parent_value), old(state.seed), old(state.other)), SizedTree::Node(z, x, Color::Black, sized_value(old(state.uncle)), sized_left(old(state.uncle)), sized_right(old(state.uncle)))));
                                        reveal(sized_value(SizedTree::Node(x, sized_context_parent(at(iteration,state.outer), 0), Color::Red, old(state.grand_value), SizedTree::Node(y, x, Color::Black, old(state.parent_value), old(state.seed), old(state.other)), SizedTree::Node(z, x, Color::Black, sized_value(old(state.uncle)), sized_left(old(state.uncle)), sized_right(old(state.uncle)))))); close();
                                    }
                                    have sized_parent_is(focus.model,sized_context_parent(path.model,0)) == 1 by {
                                        rewrite(focus.model, SizedTree::Node(x, sized_context_parent(at(iteration,state.outer), 0), Color::Red, old(state.grand_value), SizedTree::Node(y, x, Color::Black, old(state.parent_value), old(state.seed), old(state.other)), SizedTree::Node(z, x, Color::Black, sized_value(old(state.uncle)), sized_left(old(state.uncle)), sized_right(old(state.uncle)))));
                                        rewrite(path.model, SizedContext::Left(a, ancestor, shade, value, sibling_model, up_model));
                                        rewrite(at(iteration,state.outer), SizedContext::Left(a, ancestor, shade, value, sibling_model, up_model));
                                        reveal(sized_parent_is(SizedTree::Node(x, sized_context_parent(SizedContext::Left(a, ancestor, shade, value, sibling_model, up_model), 0), Color::Red, old(state.grand_value), SizedTree::Node(y, x, Color::Black, old(state.parent_value), old(state.seed), old(state.other)), SizedTree::Node(z, x, Color::Black, sized_value(old(state.uncle)), sized_left(old(state.uncle)), sized_right(old(state.uncle)))),sized_context_parent(SizedContext::Left(a, ancestor, shade, value, sibling_model, up_model),0)));
                                        rewrite(sized_parent_is(SizedTree::Node(x, sized_context_parent(SizedContext::Left(a, ancestor, shade, value, sibling_model, up_model), 0), Color::Red, old(state.grand_value), SizedTree::Node(y, x, Color::Black, old(state.parent_value), old(state.seed), old(state.other)), SizedTree::Node(z, x, Color::Black, sized_value(old(state.uncle)), sized_left(old(state.uncle)), sized_right(old(state.uncle)))),sized_context_parent(SizedContext::Left(a, ancestor, shade, value, sibling_model, up_model),0)), ((if sized_context_parent(SizedContext::Left(a, ancestor, shade, value, sibling_model, up_model), 0) == sized_context_parent(SizedContext::Left(a, ancestor, shade, value, sibling_model, up_model), 0) { 1 } else { 0 }) as int32)); close();
                                    }
                                    let { whole: whole } = restore_sized_context(x,root->rb_node,0,cached_total, { path: path, sub: focus });
                                    have whole.model == sized_plug(SizedContext::Left(a, ancestor, shade, value, sibling_model, up_model), sized_context_flip_subtree(SizedContextFlipPhase::Done(x,y,z), old(node), SizedContext::Left(a, ancestor, shade, value, sibling_model, up_model), old(state.seed), old(state.parent_value), old(state.grand_value), old(state.other), old(state.uncle))) by {
                                        reveal(sized_context_flip_subtree(SizedContextFlipPhase::Done(x,y,z), old(node), SizedContext::Left(a, ancestor, shade, value, sibling_model, up_model), old(state.seed), old(state.parent_value), old(state.grand_value), old(state.other), old(state.uncle)));
                                        rewrite(sized_context_flip_subtree(SizedContextFlipPhase::Done(x,y,z), old(node), SizedContext::Left(a, ancestor, shade, value, sibling_model, up_model), old(state.seed), old(state.parent_value), old(state.grand_value), old(state.other), old(state.uncle)), SizedTree::Node(x, sized_context_parent(SizedContext::Left(a, ancestor, shade, value, sibling_model, up_model), 0), Color::Red(), (old(state.grand_value) as int32), SizedTree::Node(y, x, Color::Black(), (old(state.parent_value) as int32), old(state.seed), old(state.other)), SizedTree::Node(z, x, Color::Black(), sized_value(old(state.uncle)), sized_left(old(state.uncle)), sized_right(old(state.uncle))))); close();
                                    }
                                    have whole.model == sized_plug(old(state.outer), sized_context_flip_subtree(sized_context_flip_finish(old(state.phase)), old(node), old(state.outer), old(state.seed), old(state.parent_value), old(state.grand_value), old(state.other), old(state.uncle))) by {
                                        rewrite(sized_context_flip_finish(old(state.phase)), SizedContextFlipPhase::Done(x,y,z));
                                        rewrite(old(state.outer), SizedContext::Left(a, ancestor, shade, value, sibling_model, up_model)); close();
                                    }
                                    let state = fold(sized_context_flip_at(old(node),root), { phase: SizedContextFlipPhase::Done(x,y,z), model: whole.model, context: SizedContext::Top, outer: SizedContext::Left(a, ancestor, shade, value, sibling_model, up_model), seed: old(state.seed), parent_value: old(state.parent_value), grand_value: old(state.grand_value), other: old(state.other), uncle: old(state.uncle), whole: whole });
                                    have state.model == sized_plug(old(state.outer), sized_context_flip_subtree(sized_context_flip_finish(old(state.phase)), old(node), old(state.outer), old(state.seed), old(state.parent_value), old(state.grand_value), old(state.other), old(state.uncle))) by { close(); }
                                    have state.phase == sized_context_flip_finish(old(state.phase)) by {
                                        rewrite(state.phase, SizedContextFlipPhase::Done(x,y,z));
                                        close();
                                    }
                                    step();
                                },
                                SizedContext::Right(a, ancestor, shade, value, sibling_model, up_model) => {
                                    reveal(sized_context_parent(SizedContext::Right(a, ancestor, shade, value, sibling_model, up_model),0));
                                    have parent == a by {
                                        rewrite(parent, sized_context_parent(at(iteration,state.outer),0));
                                        rewrite(at(iteration,state.outer), SizedContext::Right(a, ancestor, shade, value, sibling_model, up_model));
                                        rewrite(sized_context_parent(SizedContext::Right(a, ancestor, shade, value, sibling_model, up_model),0), a); close();
                                    }
                                    reveal(sized_context_flip_black(SizedContext::Right(a, ancestor, shade, value, sibling_model, up_model)));
                                    have color_bit(shade) == 1 by {
                                        rewrite(color_bit(shade), sized_context_flip_black(SizedContext::Right(a, ancestor, shade, value, sibling_model, up_model)));
                                        rewrite(SizedContext::Right(a, ancestor, shade, value, sibling_model, up_model), at(iteration,state.outer)); close();
                                    }
                                    let { metadata: a_size, sibling: sibling, up: up } = unfold(path);
                                    have (a->__rb_parent_color & 1) == 1 by {
                                        rewrite((a->__rb_parent_color & 1), color_bit(shade));
                                        rewrite(color_bit(shade), 1); close();
                                    }
                                    step(); step();
                                    let path = fold(sized_context_at(x,root->rb_node,0,cached_total), { model: SizedContext::Right(a, ancestor, shade, value, sibling_model, up_model), metadata: a_size, sibling: sibling, up: up });
                                    step();
                                    have sized_value(focus.model) == old(state.grand_value) by {
                                        rewrite(focus.model, SizedTree::Node(x, sized_context_parent(at(iteration,state.outer), 0), Color::Red, old(state.grand_value), SizedTree::Node(y, x, Color::Black, old(state.parent_value), old(state.seed), old(state.other)), SizedTree::Node(z, x, Color::Black, sized_value(old(state.uncle)), sized_left(old(state.uncle)), sized_right(old(state.uncle)))));
                                        reveal(sized_value(SizedTree::Node(x, sized_context_parent(at(iteration,state.outer), 0), Color::Red, old(state.grand_value), SizedTree::Node(y, x, Color::Black, old(state.parent_value), old(state.seed), old(state.other)), SizedTree::Node(z, x, Color::Black, sized_value(old(state.uncle)), sized_left(old(state.uncle)), sized_right(old(state.uncle)))))); close();
                                    }
                                    have sized_parent_is(focus.model,sized_context_parent(path.model,0)) == 1 by {
                                        rewrite(focus.model, SizedTree::Node(x, sized_context_parent(at(iteration,state.outer), 0), Color::Red, old(state.grand_value), SizedTree::Node(y, x, Color::Black, old(state.parent_value), old(state.seed), old(state.other)), SizedTree::Node(z, x, Color::Black, sized_value(old(state.uncle)), sized_left(old(state.uncle)), sized_right(old(state.uncle)))));
                                        rewrite(path.model, SizedContext::Right(a, ancestor, shade, value, sibling_model, up_model));
                                        rewrite(at(iteration,state.outer), SizedContext::Right(a, ancestor, shade, value, sibling_model, up_model));
                                        reveal(sized_parent_is(SizedTree::Node(x, sized_context_parent(SizedContext::Right(a, ancestor, shade, value, sibling_model, up_model), 0), Color::Red, old(state.grand_value), SizedTree::Node(y, x, Color::Black, old(state.parent_value), old(state.seed), old(state.other)), SizedTree::Node(z, x, Color::Black, sized_value(old(state.uncle)), sized_left(old(state.uncle)), sized_right(old(state.uncle)))),sized_context_parent(SizedContext::Right(a, ancestor, shade, value, sibling_model, up_model),0)));
                                        rewrite(sized_parent_is(SizedTree::Node(x, sized_context_parent(SizedContext::Right(a, ancestor, shade, value, sibling_model, up_model), 0), Color::Red, old(state.grand_value), SizedTree::Node(y, x, Color::Black, old(state.parent_value), old(state.seed), old(state.other)), SizedTree::Node(z, x, Color::Black, sized_value(old(state.uncle)), sized_left(old(state.uncle)), sized_right(old(state.uncle)))),sized_context_parent(SizedContext::Right(a, ancestor, shade, value, sibling_model, up_model),0)), ((if sized_context_parent(SizedContext::Right(a, ancestor, shade, value, sibling_model, up_model), 0) == sized_context_parent(SizedContext::Right(a, ancestor, shade, value, sibling_model, up_model), 0) { 1 } else { 0 }) as int32)); close();
                                    }
                                    let { whole: whole } = restore_sized_context(x,root->rb_node,0,cached_total, { path: path, sub: focus });
                                    have whole.model == sized_plug(SizedContext::Right(a, ancestor, shade, value, sibling_model, up_model), sized_context_flip_subtree(SizedContextFlipPhase::Done(x,y,z), old(node), SizedContext::Right(a, ancestor, shade, value, sibling_model, up_model), old(state.seed), old(state.parent_value), old(state.grand_value), old(state.other), old(state.uncle))) by {
                                        reveal(sized_context_flip_subtree(SizedContextFlipPhase::Done(x,y,z), old(node), SizedContext::Right(a, ancestor, shade, value, sibling_model, up_model), old(state.seed), old(state.parent_value), old(state.grand_value), old(state.other), old(state.uncle)));
                                        rewrite(sized_context_flip_subtree(SizedContextFlipPhase::Done(x,y,z), old(node), SizedContext::Right(a, ancestor, shade, value, sibling_model, up_model), old(state.seed), old(state.parent_value), old(state.grand_value), old(state.other), old(state.uncle)), SizedTree::Node(x, sized_context_parent(SizedContext::Right(a, ancestor, shade, value, sibling_model, up_model), 0), Color::Red(), (old(state.grand_value) as int32), SizedTree::Node(y, x, Color::Black(), (old(state.parent_value) as int32), old(state.seed), old(state.other)), SizedTree::Node(z, x, Color::Black(), sized_value(old(state.uncle)), sized_left(old(state.uncle)), sized_right(old(state.uncle))))); close();
                                    }
                                    have whole.model == sized_plug(old(state.outer), sized_context_flip_subtree(sized_context_flip_finish(old(state.phase)), old(node), old(state.outer), old(state.seed), old(state.parent_value), old(state.grand_value), old(state.other), old(state.uncle))) by {
                                        rewrite(sized_context_flip_finish(old(state.phase)), SizedContextFlipPhase::Done(x,y,z));
                                        rewrite(old(state.outer), SizedContext::Right(a, ancestor, shade, value, sibling_model, up_model)); close();
                                    }
                                    let state = fold(sized_context_flip_at(old(node),root), { phase: SizedContextFlipPhase::Done(x,y,z), model: whole.model, context: SizedContext::Top, outer: SizedContext::Right(a, ancestor, shade, value, sibling_model, up_model), seed: old(state.seed), parent_value: old(state.parent_value), grand_value: old(state.grand_value), other: old(state.other), uncle: old(state.uncle), whole: whole });
                                    have state.model == sized_plug(old(state.outer), sized_context_flip_subtree(sized_context_flip_finish(old(state.phase)), old(node), old(state.outer), old(state.seed), old(state.parent_value), old(state.grand_value), old(state.other), old(state.uncle))) by { close(); }
                                    have state.phase == sized_context_flip_finish(old(state.phase)) by {
                                        rewrite(state.phase, SizedContextFlipPhase::Done(x,y,z));
                                        close();
                                    }
                                    step();
                                },
                            }
                        },
                        SizedContextFlipPhase::Before(x, y, z) => {
                            have parent == y by {
                                rewrite(parent, sized_context_flip_parent(state.phase, state.outer));
                                rewrite(state.phase, SizedContextFlipPhase::Before(x, y, z));
                                reveal(sized_context_flip_parent(SizedContextFlipPhase::Before(x, y, z),state.outer));
                                rewrite(sized_context_flip_parent(SizedContextFlipPhase::Before(x, y, z),state.outer), y); close();
                            }
                            have node == old(node) by {
                                rewrite(node, sized_context_flip_focus(state.phase,old(node)));
                                rewrite(state.phase, SizedContextFlipPhase::Before(x, y, z));
                                reveal(sized_context_flip_focus(SizedContextFlipPhase::Before(x, y, z),old(node)));
                                rewrite(sized_context_flip_focus(SizedContextFlipPhase::Before(x, y, z),old(node)), old(node)); close();
                            }
                            let { focus: focus, path: path, grand_value: cached_total } = unfold(state);
                            let { metadata: p_size, sibling: p_right, up: g_path } = unfold(path);
                            let { metadata: g_size, sibling: u_tree, up: top } = unfold(g_path);
                            let { metadata: u_size, left: u_left, right: u_right } = unfold(u_tree);
                            have y->rb_left != y by close();
                            have y->rb_right != y by close();
                            have x->rb_left != x by close();
                            have x->rb_right != x by close();
                            have z->rb_right != z by close();
                            have z->rb_left != z by close();
                            reveal(color_bit(Color::Red)); reveal(color_bit(Color::Black));
                            have y->__rb_parent_color == address(x) by {
                                rewrite(y->__rb_parent_color, address(x) + (y->__rb_parent_color & 1));
                                rewrite((y->__rb_parent_color & 1), color_bit(Color::Red));
                                rewrite(color_bit(Color::Red), 0); close();
                            }
                            have ((x->__rb_parent_color & ~3) as (struct rb_node *)) == sized_context_parent(at(iteration,state.outer),0) by { close(); }
                            mark c0; step();
                            have *((&x->__rb_parent_color) as (int32 **)) == at(c0, *((&x->__rb_parent_color) as (int32 **))) by close();
                            have ((x->__rb_parent_color & ~3) as (struct rb_node *)) == sized_context_parent(at(iteration,state.outer),0) by { close(); }
                            mark c1; step();
                            have *((&x->__rb_parent_color) as (int32 **)) == at(c1, *((&x->__rb_parent_color) as (int32 **))) by close();
                            have ((x->__rb_parent_color & ~3) as (struct rb_node *)) == sized_context_parent(at(iteration,state.outer),0) by { close(); }
                            mark c2; step();
                            have *((&x->__rb_parent_color) as (int32 **)) == at(c2, *((&x->__rb_parent_color) as (int32 **))) by close();
                            have ((x->__rb_parent_color & ~3) as (struct rb_node *)) == sized_context_parent(at(iteration,state.outer),0) by { close(); }
                            mark c3; step();
                            have *((&x->__rb_parent_color) as (int32 **)) == at(c3, *((&x->__rb_parent_color) as (int32 **))) by close();
                            have ((x->__rb_parent_color & ~3) as (struct rb_node *)) == sized_context_parent(at(iteration,state.outer),0) by { close(); }
                            mark c4; step();
                            have *((&x->__rb_parent_color) as (int32 **)) == at(c4, *((&x->__rb_parent_color) as (int32 **))) by close();
                            have ((x->__rb_parent_color & ~3) as (struct rb_node *)) == sized_context_parent(at(iteration,state.outer),0) by { close(); }
                            mark c5; step();
                            have *((&x->__rb_parent_color) as (int32 **)) == at(c5, *((&x->__rb_parent_color) as (int32 **))) by close();
                            have ((x->__rb_parent_color & ~3) as (struct rb_node *)) == sized_context_parent(at(iteration,state.outer),0) by { close(); }
                            have gparent == x by close();
                            step();
                            have *((&x->__rb_parent_color) as (int32 **)) == at(statement(1).statement(3).entry, *((&x->__rb_parent_color) as (int32 **))) by close();
                            have ((x->__rb_parent_color & ~3) as (struct rb_node *)) == sized_context_parent(at(iteration,state.outer),0) by { close(); }
                            mark c7; step();
                            have *((&x->__rb_parent_color) as (int32 **)) == at(c7, *((&x->__rb_parent_color) as (int32 **))) by close();
                            have ((x->__rb_parent_color & ~3) as (struct rb_node *)) == sized_context_parent(at(iteration,state.outer),0) by { close(); }
                            have tmp == z by { close(); }
                            have gparent == x by { close(); }
                            have parent == y by { close(); }
                            let links = fold(sized_context_flip_links(root, x, y, z), {
                                top: root->rb_node, xl: x->rb_left, xr: x->rb_right,
                                yl: y->rb_left, yr: y->rb_right, zl: z->rb_left, zr: z->rb_right
                            });
                            let parent_word = fold(sized_context_flip_typed_parent_word(x), {
                                link: SizedContextFlipParent::At(((x->__rb_parent_color & ~3) as (struct rb_node*))),
                                word: x->__rb_parent_color
                            });
                            step();
                            step();
                            have aligned(gparent, 8) by close();
                            have (address(gparent) | 1) == address(gparent) + 1 by {
                                deduce(aligned(gparent, 8));
                            }
                            let uncle_word = fold(sized_context_flip_black_word(tmp, gparent), {
                                word: tmp->__rb_parent_color
                            });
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
                            step();
                            let { kept: parent_word } = step(insert::rb_parent, { word: parent_word });
                            step();
                            unfold(parent_word);
                            step();
                            unfold(uncle_word);
                            unfold(black_parent_word);
                            unfold(links);
                            have parent == sized_context_parent(at(iteration,state.outer),0) by close();
                            have x->__rb_parent_color == address(parent) by close();
                            have aligned(parent, 8) by close();
                            have (address(parent) & 7u64) == 0u64 by {
                                deduce(aligned(parent, 8));
                            }
                            have (7u64 & 1u64) == 1u64 by close();
                            apply(click::integer::uint64_mask_subset(address(parent), 7u64, 1u64));
                            have (x->__rb_parent_color & 1) == 0 by {
                                rewrite(x->__rb_parent_color, address(parent));
                                close();
                            }
                            have x->__rb_parent_color == address(sized_context_parent(at(iteration,state.outer),0)) + (x->__rb_parent_color & 1) by {
                                rewrite(x->__rb_parent_color, address(parent));
                                rewrite(sized_context_parent(at(iteration,state.outer),0), parent);
                                rewrite((address(parent) & 1u64), 0u64);
                                close();
                            }
                            have to_integer(sized_value(old(state.uncle))) == 1 + to_integer(sized_value(sized_left(old(state.uncle)))) + to_integer(sized_value(sized_right(old(state.uncle)))) by {
                                close();
                            }
                            let u_tree = fold(sized_at(z), { model: SizedTree::Node(z, x, Color::Black, sized_value(old(state.uncle)), sized_left(old(state.uncle)), sized_right(old(state.uncle))), metadata: u_size, left: u_left, right: u_right });
                            have sized_parent_is(focus.model,y) == 1 by {
                                rewrite(focus.model, old(state.seed));
                                rewrite(old(state.seed), SizedTree::Node(old(node), y, Color::Red, sized_value(old(state.seed)), sized_left(old(state.seed)), sized_right(old(state.seed))));
                                reveal(sized_parent_is(SizedTree::Node(old(node), y, Color::Red, sized_value(old(state.seed)), sized_left(old(state.seed)), sized_right(old(state.seed))),y));
                                rewrite(sized_parent_is(SizedTree::Node(old(node), y, Color::Red, sized_value(old(state.seed)), sized_left(old(state.seed)), sized_right(old(state.seed))),y), ((if y == y { 1 } else { 0 }) as int32)); close();
                            }
                            have sized_parent_is(old(state.other),y) == 1 by {
                                rewrite(old(state.other), at(iteration,state.other)); close();
                            }
                            reveal(sized_value(old(state.seed)));
                            have to_integer(old(state.parent_value)) == 1 + to_integer(sized_value(old(state.seed))) + to_integer(sized_value(old(state.other))) by {
                                close();
                            }
                            let p_tree = fold(sized_at(y), { model: SizedTree::Node(y, x, Color::Black, old(state.parent_value), old(state.seed), old(state.other)), metadata: p_size, left: focus, right: p_right });
                            have sized_parent_is(p_tree.model,x) == 1 by {
                                rewrite(p_tree.model, SizedTree::Node(y, x, Color::Black, old(state.parent_value), old(state.seed), old(state.other)));
                                reveal(sized_parent_is(SizedTree::Node(y, x, Color::Black, old(state.parent_value), old(state.seed), old(state.other)),x));
                                rewrite(sized_parent_is(SizedTree::Node(y, x, Color::Black, old(state.parent_value), old(state.seed), old(state.other)),x), ((if x == x { 1 } else { 0 }) as int32)); close();
                            }
                            have sized_parent_is(u_tree.model,x) == 1 by {
                                rewrite(u_tree.model, SizedTree::Node(z, x, Color::Black, sized_value(old(state.uncle)), sized_left(old(state.uncle)), sized_right(old(state.uncle))));
                                reveal(sized_parent_is(SizedTree::Node(z, x, Color::Black, sized_value(old(state.uncle)), sized_left(old(state.uncle)), sized_right(old(state.uncle))),x));
                                rewrite(sized_parent_is(SizedTree::Node(z, x, Color::Black, sized_value(old(state.uncle)), sized_left(old(state.uncle)), sized_right(old(state.uncle))),x), ((if x == x { 1 } else { 0 }) as int32)); close();
                            }
                            reveal(sized_value(SizedTree::Node(y, x, Color::Black, old(state.parent_value), old(state.seed), old(state.other))));
                            reveal(sized_value(SizedTree::Node(z, x, Color::Black, sized_value(old(state.uncle)), sized_left(old(state.uncle)), sized_right(old(state.uncle)))));
                            reveal(sized_value(old(state.uncle)));
                            have to_integer(old(state.grand_value)) == 1 + to_integer(sized_value(SizedTree::Node(y, x, Color::Black, old(state.parent_value), old(state.seed), old(state.other)))) + to_integer(sized_value(SizedTree::Node(z, x, Color::Black, sized_value(old(state.uncle)), sized_left(old(state.uncle)), sized_right(old(state.uncle))))) by {
                                close();
                            }
                            let focus = fold(sized_at(x), { model: SizedTree::Node(x, sized_context_parent(at(iteration,state.outer),0), Color::Red, old(state.grand_value), SizedTree::Node(y, x, Color::Black, old(state.parent_value), old(state.seed), old(state.other)), SizedTree::Node(z, x, Color::Black, sized_value(old(state.uncle)), sized_left(old(state.uncle)), sized_right(old(state.uncle)))), metadata: g_size, left: p_tree, right: u_tree });
                            let state = fold(sized_context_flip_at(old(node),root), { phase: SizedContextFlipPhase::After(x, y, z), model: SizedTree::Node(x, sized_context_parent(at(iteration,state.outer),0), Color::Red, old(state.grand_value), SizedTree::Node(y, x, Color::Black, old(state.parent_value), old(state.seed), old(state.other)), SizedTree::Node(z, x, Color::Black, sized_value(old(state.uncle)), sized_left(old(state.uncle)), sized_right(old(state.uncle)))), context: at(iteration,state.outer), outer: at(iteration,state.outer), seed: old(state.seed), parent_value: old(state.parent_value), grand_value: old(state.grand_value), other: old(state.other), uncle: old(state.uncle), focus: focus, path: top });
                            apply(sized_context_depth_nonnegative(state.outer));
                            have 0 <= sized_context_depth(state.context) by { rewrite(state.context, state.outer); close(); }
                            have sized_context_depth(state.context) < sized_context_depth(at(iteration,state.context)) by {
                                rewrite(state.context, at(iteration,state.outer));
                                rewrite(at(iteration,state.context), SizedContext::Left(y, x, Color::Red, old(state.parent_value), old(state.other), SizedContext::Left(x, sized_context_parent(at(iteration,state.outer),0), Color::Black, old(state.grand_value), old(state.uncle), at(iteration,state.outer))));
                                reveal(sized_context_depth(SizedContext::Left(y, x, Color::Red, old(state.parent_value), old(state.other), SizedContext::Left(x, sized_context_parent(at(iteration,state.outer),0), Color::Black, old(state.grand_value), old(state.uncle), at(iteration,state.outer)))));
                                rewrite(sized_context_depth(SizedContext::Left(y, x, Color::Red, old(state.parent_value), old(state.other), SizedContext::Left(x, sized_context_parent(at(iteration,state.outer),0), Color::Black, old(state.grand_value), old(state.uncle), at(iteration,state.outer)))), sized_context_depth(SizedContext::Left(x, sized_context_parent(at(iteration,state.outer),0), Color::Black, old(state.grand_value), old(state.uncle), at(iteration,state.outer))) + 1);
                                reveal(sized_context_depth(SizedContext::Left(x, sized_context_parent(at(iteration,state.outer),0), Color::Black, old(state.grand_value), old(state.uncle), at(iteration,state.outer))));
                                rewrite(sized_context_depth(SizedContext::Left(x, sized_context_parent(at(iteration,state.outer),0), Color::Black, old(state.grand_value), old(state.uncle), at(iteration,state.outer))), sized_context_depth(at(iteration,state.outer)) + 1);
                                deduce();
                            }
                            reveal(sized_context_flip_focus(SizedContextFlipPhase::After(x, y, z),old(node)));
                            reveal(sized_context_flip_parent(SizedContextFlipPhase::After(x, y, z),state.outer));
                            reveal(sized_context_flip_finish(SizedContextFlipPhase::Before(x, y, z)));
                            have sized_context_flip_finish(state.phase) == sized_context_flip_finish(old(state.phase)) by {
                                rewrite(state.phase, SizedContextFlipPhase::After(x, y, z));
                                reveal(sized_context_flip_finish(SizedContextFlipPhase::After(x, y, z)));
                                rewrite(sized_context_flip_finish(SizedContextFlipPhase::After(x, y, z)), SizedContextFlipPhase::Done(x, y, z));
                                rewrite(SizedContextFlipPhase::Done(x, y, z), sized_context_flip_finish(SizedContextFlipPhase::Before(x, y, z)));
                                rewrite(SizedContextFlipPhase::Before(x, y, z), at(iteration,state.phase)); close();
                            }
                            have sized_context_flip_running(state.phase) == 1 by {
                                rewrite(state.phase, SizedContextFlipPhase::After(x, y, z));
                                reveal(sized_context_flip_running(SizedContextFlipPhase::After(x, y, z)));
                                rewrite(sized_context_flip_running(SizedContextFlipPhase::After(x, y, z)), (1 as int32)); close();
                            }
                            step();
                        },
                    }
                }
            }
            have sized_context_flip_finish(state.phase) == sized_context_flip_finish(old(state.phase)) by close();
            match state.phase {
                SizedContextFlipPhase::Before(x, y, z) => {
                    have sized_context_flip_running(state.phase) == 1 by {
                        rewrite(state.phase, SizedContextFlipPhase::Before(x, y, z));
                        reveal(sized_context_flip_running(SizedContextFlipPhase::Before(x, y, z)));
                        rewrite(sized_context_flip_running(SizedContextFlipPhase::Before(x, y, z)), (1 as int32));
                        close();
                    }
                    close();
                },
                SizedContextFlipPhase::After(x, y, z) => {
                    have sized_context_flip_running(state.phase) == 1 by {
                        rewrite(state.phase, SizedContextFlipPhase::After(x, y, z));
                        reveal(sized_context_flip_running(SizedContextFlipPhase::After(x, y, z)));
                        rewrite(sized_context_flip_running(SizedContextFlipPhase::After(x, y, z)), (1 as int32));
                        close();
                    }
                    close();
                },
                SizedContextFlipPhase::Done(x, y, z) => {
                    have state.phase == sized_context_flip_finish(state.phase) by {
                        rewrite(state.phase, SizedContextFlipPhase::Done(x, y, z));
                        reveal(sized_context_flip_finish(SizedContextFlipPhase::Done(x, y, z)));
                        rewrite(sized_context_flip_finish(SizedContextFlipPhase::Done(x, y, z)), SizedContextFlipPhase::Done(x, y, z));
                        close();
                    }
                    have state.phase == sized_context_flip_finish(old(state.phase)) by {
                        rewrite(sized_context_flip_finish(old(state.phase)), sized_context_flip_finish(state.phase));
                        close();
                    }
                },
            }
            step_until(function.exit);
        },
    }
}

void insert::__rb_insert_augmented(struct rb_node* node, struct rb_root* root,
                  void (*augment_rotate)(struct rb_node*, struct rb_node*)) {
    owns state: sized_context_flip_at(node, root);
    requires sized_context_flip_pending(state.phase) == 1;
    ensures state.other == old(state.other);
    ensures state.uncle == old(state.uncle);
    ensures state.seed == old(state.seed);
    ensures state.parent_value == old(state.parent_value);
    ensures state.grand_value == old(state.grand_value);
    ensures state.phase == sized_context_flip_finish(old(state.phase));
    ensures state.model == sized_plug(old(state.outer), sized_context_flip_subtree(sized_context_flip_finish(old(state.phase)), node, old(state.outer), old(state.seed), old(state.parent_value), old(state.grand_value), old(state.other), old(state.uncle)));
} by {
    step(insert::__rb_insert, { state: state });
}

void insert::rb_insert_augmented(struct rb_node* node, struct rb_root* root,
                  const struct rb_augment_callbacks* augment) {
    views augment->rotate;
    owns state: sized_context_flip_at(node, root);
    requires sized_context_flip_pending(state.phase) == 1;
    ensures state.other == old(state.other);
    ensures state.uncle == old(state.uncle);
    ensures state.seed == old(state.seed);
    ensures state.parent_value == old(state.parent_value);
    ensures state.grand_value == old(state.grand_value);
    ensures state.phase == sized_context_flip_finish(old(state.phase));
    ensures state.model == sized_plug(old(state.outer), sized_context_flip_subtree(sized_context_flip_finish(old(state.phase)), node, old(state.outer), old(state.seed), old(state.parent_value), old(state.grand_value), old(state.other), old(state.uncle)));
} by {
    have separate(state, memory(augment->rotate)) by close();
    step(insert::__rb_insert_augmented, { state: state });
}
