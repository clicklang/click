// The two stopping cases shared by arbitrary insertion color-flip chains.
verifying "rb_insert_augmented.c";
verifying "rbtree_size_compute.c";
verifying "rbtree_size_copy.c";
import "rbtree_size_insert_flips.click";

// Retain complete node observations through read-only C steps.
resource flip_boundary_node_frame(p: struct rb_node*, up: struct rb_node*) {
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

resource flip_boundary_root_link(root: struct rb_root*) {
    field node: struct rb_node*;
    owns root->rb_node;
    fact root->rb_node == node;
}

// Carry the common observations through the join of the stopping paths.
resource flip_boundary_frame(root: struct rb_root*) {
    field root_node: struct rb_node*;
    field chain: SizedFlipChain;
    field model: SizedTree;
    field context: SizedContext;
    match model {
        SizedTree::Empty => { fact false; },
        SizedTree::Node(node, parent, shade, value, left, right) => {
            owns root->rb_node;
            owns focus: sized_at(node);
            owns path: sized_context_at(node, root->rb_node, 0, value);
            fact focus.model == model;
            fact path.model == context;
            fact parent == sized_context_parent(context, 0);
            fact root->rb_node == root_node;
        },
    }
}

theorem sized_flip_black_root_has_parent(
    identity: struct rb_node*, parent: struct rb_node*, value: int32, left: SizedTree, right: SizedTree
) {
    ensures sized_parent_is(SizedTree::Node(identity, parent, Color::Black, value, left, right),
        sized_context_parent(SizedContext::Top, parent)) == 1 by {
        reveal(sized_context_parent(SizedContext::Top, parent));
        rewrite(sized_context_parent(SizedContext::Top, parent), parent);
        reveal(sized_parent_is(SizedTree::Node(identity, parent, Color::Black, value, left, right), parent));
        rewrite(sized_parent_is(SizedTree::Node(identity, parent, Color::Black, value, left, right), parent),
            (if parent == parent { 1 } else { 0 }) as int32);
        close();
    }
}

void __rb_insert(struct rb_node* node, struct rb_root* root,
                 void (*augment_rotate)(struct rb_node*, struct rb_node*)) {
    consumes state: flip_boundary_frame(root);
    requires sized_flip_stopped(state.chain) == 1;
    requires sized_flip_allowed(state.chain) == 1;
    requires state.context == sized_flip_context(state.chain);
    requires node == sized_flip_node(state.model);
    requires sized_flip_color(state.model) == 0;
    produces root->rb_node;
    produces whole: sized_at(old(root->rb_node));
    requires node->rb_left != node;
    requires node->rb_right != node;
    ensures root->rb_node == old(root->rb_node);
    ensures whole.model == sized_flip_result(old(state.chain), old(state.model));
    ensures sized_parent_is(whole.model, 0) == 1;
} by {
    match state.model {
        SizedTree::Empty => { unfold(state); close(); },
        SizedTree::Node(identity, ancestor, shade, value, left, right) => {
            have node == identity by {
                rewrite(node, sized_flip_node(state.model));
                rewrite(state.model, SizedTree::Node(identity, ancestor, shade, value, left, right));
                reveal(sized_flip_node(SizedTree::Node(identity, ancestor, shade, value, left, right)));
                rewrite(sized_flip_node(SizedTree::Node(identity, ancestor, shade, value, left, right)), identity); close();
            }
            have color_bit(shade) == 0 by {
                reveal(sized_flip_color(SizedTree::Node(identity, ancestor, shade, value, left, right)));
                rewrite(color_bit(shade), sized_flip_color(SizedTree::Node(identity, ancestor, shade, value, left, right)));
                rewrite(SizedTree::Node(identity, ancestor, shade, value, left, right), state.model); close();
            }
            let { focus: focus, path: path } = unfold(state);
            let { metadata: metadata, left: l, right: r } = unfold(focus);
            have identity->__rb_parent_color == address(ancestor) by {
                rewrite(identity->__rb_parent_color, address(ancestor) + (identity->__rb_parent_color & 1));
                rewrite((identity->__rb_parent_color & 1), color_bit(shade));
                rewrite(color_bit(shade), 0);
                have address(ancestor) + 0u64 == address(ancestor) by close();
                close();
            }
            have node->__rb_parent_color == address(ancestor) by {
                rewrite(node, identity);
                close();
            }
            have ((node->__rb_parent_color & ~3) as (struct rb_node *)) == ancestor by {
                rewrite(node, identity);
                close();
            }
            have ancestor == sized_context_parent(old(state.context), 0) by close();
            have root->rb_node == old(root->rb_node) by close();
            let initial_root = fold(flip_boundary_root_link(root), { node: old(root->rb_node) });
            let initial_focus = fold(flip_boundary_node_frame(node, ancestor), { color: shade, word: node->__rb_parent_color, left: node->rb_left, right: node->rb_right });
            step(); step(); step(); step();
            unfold(initial_focus); unfold(initial_root);
            have root->rb_node == old(root->rb_node) by close();
            let focus = fold(sized_at(node), { model: SizedTree::Node(identity, ancestor, shade, value, left, right), metadata: metadata, left: l, right: r });
            have focus.model == old(state.model) by close();
            let state = fold(flip_boundary_frame(root), {
                root_node: old(root->rb_node), chain: old(state.chain), model: old(state.model), context: old(state.context),
                focus: focus, path: path
            });
            step(); // Declare tmp before the C loop.
            loop {
                owns state: flip_boundary_frame(root);
                decreases 0;
                invariant state.model == old(state.model);
                invariant state.context == old(state.context);
                invariant state.chain == old(state.chain);
                invariant state.root_node == old(root->rb_node);
                invariant parent == ancestor;
                invariant node == old(node);
                invariant node == identity;
                initialize by close();
                maintain by {
                    let { focus: focus, path: path } = unfold(state);
                    have root->rb_node == old(root->rb_node) by close();
                    let loop_root = fold(flip_boundary_root_link(root), { node: old(root->rb_node) });
                    match old(state.chain) {
                        SizedFlipChain::LL(p, g, pv, gv, other, uncle, up) => {
                            have not (sized_flip_stopped(old(state.chain)) == 1) by {
                                rewrite(old(state.chain), SizedFlipChain::LL(p, g, pv, gv, other, uncle, up));
                                reveal(sized_flip_stopped(SizedFlipChain::LL(p, g, pv, gv, other, uncle, up)));
                                rewrite(sized_flip_stopped(SizedFlipChain::LL(p, g, pv, gv, other, uncle, up)), (0 as int32)); close();
                            }
                            close();
                        },
                        SizedFlipChain::LR(p, g, pv, gv, other, uncle, up) => {
                            have not (sized_flip_stopped(old(state.chain)) == 1) by {
                                rewrite(old(state.chain), SizedFlipChain::LR(p, g, pv, gv, other, uncle, up));
                                reveal(sized_flip_stopped(SizedFlipChain::LR(p, g, pv, gv, other, uncle, up)));
                                rewrite(sized_flip_stopped(SizedFlipChain::LR(p, g, pv, gv, other, uncle, up)), (0 as int32)); close();
                            }
                            close();
                        },
                        SizedFlipChain::RL(p, g, pv, gv, other, uncle, up) => {
                            have not (sized_flip_stopped(old(state.chain)) == 1) by {
                                rewrite(old(state.chain), SizedFlipChain::RL(p, g, pv, gv, other, uncle, up));
                                reveal(sized_flip_stopped(SizedFlipChain::RL(p, g, pv, gv, other, uncle, up)));
                                rewrite(sized_flip_stopped(SizedFlipChain::RL(p, g, pv, gv, other, uncle, up)), (0 as int32)); close();
                            }
                            close();
                        },
                        SizedFlipChain::RR(p, g, pv, gv, other, uncle, up) => {
                            have not (sized_flip_stopped(old(state.chain)) == 1) by {
                                rewrite(old(state.chain), SizedFlipChain::RR(p, g, pv, gv, other, uncle, up));
                                reveal(sized_flip_stopped(SizedFlipChain::RR(p, g, pv, gv, other, uncle, up)));
                                rewrite(sized_flip_stopped(SizedFlipChain::RR(p, g, pv, gv, other, uncle, up)), (0 as int32)); close();
                            }
                            close();
                        },
                        SizedFlipChain::Root => {
                            have path.model == SizedContext::Top by {
                                rewrite(path.model, old(state.context));
                                rewrite(old(state.context), sized_flip_context(old(state.chain)));
                                rewrite(old(state.chain), SizedFlipChain::Root);
                                reveal(sized_flip_context(SizedFlipChain::Root));
                                rewrite(sized_flip_context(SizedFlipChain::Root), SizedContext::Top()); close();
                            }
                            have parent == 0 by {
                                rewrite(parent, ancestor);
                                rewrite(ancestor, sized_context_parent(old(state.context), 0));
                                rewrite(old(state.context), sized_flip_context(old(state.chain)));
                                rewrite(old(state.chain), SizedFlipChain::Root);
                                reveal(sized_flip_context(SizedFlipChain::Root));
                                rewrite(sized_flip_context(SizedFlipChain::Root), SizedContext::Top());
                                reveal(sized_context_parent(SizedContext::Top, 0));
                                rewrite(sized_context_parent(SizedContext::Top, 0), 0); close();
                            }
                            let { metadata: metadata, left: l, right: r } = unfold(focus);
                            step(); step();
                            have identity->__rb_parent_color == 1 by close();
                            have node->__rb_parent_color == 1 by { rewrite(node, identity); close(); }
                            reveal(color_bit(Color::Black));
                            have (node->__rb_parent_color & 1) == color_bit(Color::Black) by {
                                rewrite(node->__rb_parent_color, 1);
                                rewrite(color_bit(Color::Black), 1);
                                have (1u64 & 1u64) == 1u64 by close();
                                close();
                            }
                            let focus = fold(sized_at(node), { model: SizedTree::Node(identity, 0, Color::Black, value, left, right), metadata: metadata, left: l, right: r });
                            have sized_value(focus.model) == value by {
                                rewrite(focus.model, SizedTree::Node(identity, 0, Color::Black, value, left, right));
                                reveal(sized_value(SizedTree::Node(identity, 0, Color::Black, value, left, right)));
                                rewrite(sized_value(SizedTree::Node(identity, 0, Color::Black, value, left, right)), (value as int32)); close();
                            }
                            have sized_parent_is(focus.model, sized_context_parent(path.model, 0)) == 1 by {
                                rewrite(focus.model, SizedTree::Node(identity, 0, Color::Black, value, left, right));
                                rewrite(path.model, SizedContext::Top);
                                apply(sized_flip_black_root_has_parent(identity, 0, value, left, right));
                            }
                            have sized_plug(path.model, focus.model) == sized_flip_result(old(state.chain), old(state.model)) by {
                                rewrite(path.model, SizedContext::Top);
                                rewrite(focus.model, SizedTree::Node(identity, 0, Color::Black, value, left, right));
                                rewrite(old(state.chain), SizedFlipChain::Root);
                                rewrite(old(state.model), SizedTree::Node(identity, ancestor, shade, value, left, right));
                                have ancestor == 0 by close();
                                apply(sized_flip_root_recolors_from_parent(identity, ancestor, 0, shade, value, left, right));
                                close();
                            }
                            have 0 == sized_context_parent(SizedContext::Top, 0) by {
                                reveal(sized_context_parent(SizedContext::Top, 0));
                                rewrite(sized_context_parent(SizedContext::Top, 0), 0); close();
                            }
                            unfold(loop_root);
                            have root->rb_node == old(root->rb_node) by close();
                            let state = fold(flip_boundary_frame(root), {
                                root_node: old(root->rb_node), chain: old(state.chain), model: SizedTree::Node(identity, 0, Color::Black, value, left, right), context: SizedContext::Top,
                                focus: focus, path: path
                            });
                            have sized_plug(state.context, state.model) == sized_flip_result(old(state.chain), old(state.model)) by close();
                            step();
                        },
                        SizedFlipChain::Stop(ctx) => {
                            have path.model == ctx by {
                                rewrite(path.model, old(state.context));
                                rewrite(old(state.context), sized_flip_context(old(state.chain)));
                                rewrite(old(state.chain), SizedFlipChain::Stop(ctx));
                                reveal(sized_flip_context(SizedFlipChain::Stop(ctx)));
                                rewrite(sized_flip_context(SizedFlipChain::Stop(ctx)), ctx); close();
                            }
                            have sized_flip_black_boundary(ctx) == 1 by {
                                reveal(sized_flip_allowed(SizedFlipChain::Stop(ctx)));
                                rewrite(sized_flip_black_boundary(ctx), sized_flip_allowed(SizedFlipChain::Stop(ctx)));
                                rewrite(SizedFlipChain::Stop(ctx), old(state.chain)); close();
                            }
                            match ctx {
                                SizedContext::Top => {
                                    have not (sized_flip_black_boundary(ctx) == 1) by {
                                        rewrite(ctx, SizedContext::Top);
                                        reveal(sized_flip_black_boundary(SizedContext::Top));
                                        rewrite(sized_flip_black_boundary(SizedContext::Top), (0 as int32)); close();
                                    }
                                    close();
                                },
                                SizedContext::Left(a, gp, color, cached, sibling, up) => {
                                    have parent == a by {
                                        rewrite(parent, ancestor);
                                        rewrite(ancestor, sized_context_parent(old(state.context), 0));
                                        rewrite(old(state.context), path.model);
                                        rewrite(path.model, ctx); rewrite(ctx, SizedContext::Left(a, gp, color, cached, sibling, up));
                                        reveal(sized_context_parent(SizedContext::Left(a, gp, color, cached, sibling, up), 0));
                                        rewrite(sized_context_parent(SizedContext::Left(a, gp, color, cached, sibling, up), 0), a); close();
                                    }
                                    have color_bit(color) == 1 by {
                                        reveal(sized_flip_black_boundary(SizedContext::Left(a, gp, color, cached, sibling, up)));
                                        rewrite(color_bit(color), sized_flip_black_boundary(SizedContext::Left(a, gp, color, cached, sibling, up)));
                                        rewrite(SizedContext::Left(a, gp, color, cached, sibling, up), ctx); close();
                                    }
                                    let { metadata: a_size, sibling: held_sibling, up: held_up } = unfold(path);
                                    have (a->__rb_parent_color & 1) == 1 by {
                                        rewrite((a->__rb_parent_color & 1), color_bit(color));
                                        rewrite(color_bit(color), 1); close();
                                    }
                                    step(); step(); step();
                                    unfold(loop_root);
                                    have root->rb_node == old(root->rb_node) by close();
                                    let path = fold(sized_context_at(node, root->rb_node, 0, value), { model: SizedContext::Left(a, gp, color, cached, sibling, up), metadata: a_size, sibling: held_sibling, up: held_up });
                                    have sized_value(focus.model) == value by {
                                        rewrite(focus.model, old(state.model));
                                        rewrite(old(state.model), SizedTree::Node(identity, ancestor, shade, value, left, right));
                                        reveal(sized_value(SizedTree::Node(identity, ancestor, shade, value, left, right)));
                                        rewrite(sized_value(SizedTree::Node(identity, ancestor, shade, value, left, right)), (value as int32)); close();
                                    }
                                    have sized_parent_is(focus.model, sized_context_parent(path.model, 0)) == 1 by {
                                        rewrite(focus.model, old(state.model));
                                        rewrite(old(state.model), SizedTree::Node(identity, ancestor, shade, value, left, right));
                                        reveal(sized_parent_is(SizedTree::Node(identity, ancestor, shade, value, left, right), sized_context_parent(path.model, 0)));
                                        rewrite(sized_parent_is(SizedTree::Node(identity, ancestor, shade, value, left, right), sized_context_parent(path.model, 0)), ((if ancestor == sized_context_parent(path.model, 0) { 1 } else { 0 }) as int32));
                                        rewrite(ancestor, sized_context_parent(old(state.context), 0));
                                        rewrite(old(state.context), ctx);
                                        rewrite(ctx, SizedContext::Left(a, gp, color, cached, sibling, up));
                                        rewrite(SizedContext::Left(a, gp, color, cached, sibling, up), path.model);
                                        close();
                                    }
                                    have sized_plug(path.model, focus.model) == sized_flip_result(old(state.chain), old(state.model)) by {
                                        rewrite(old(state.chain), SizedFlipChain::Stop(ctx));
                                        reveal(sized_flip_result(SizedFlipChain::Stop(ctx), old(state.model)));
                                        rewrite(sized_flip_result(SizedFlipChain::Stop(ctx), old(state.model)), sized_plug(ctx, old(state.model)));
                                        rewrite(focus.model, old(state.model));
                                        rewrite(path.model, SizedContext::Left(a, gp, color, cached, sibling, up)); rewrite(SizedContext::Left(a, gp, color, cached, sibling, up), ctx); close();
                                    }
                                    have ancestor == sized_context_parent(SizedContext::Left(a, gp, color, cached, sibling, up), 0) by {
                                        rewrite(ancestor, parent);
                                        reveal(sized_context_parent(SizedContext::Left(a, gp, color, cached, sibling, up), 0));
                                        rewrite(sized_context_parent(SizedContext::Left(a, gp, color, cached, sibling, up), 0), a); close();
                                    }
                                    let state = fold(flip_boundary_frame(root), {
                                        root_node: old(root->rb_node), chain: old(state.chain), model: SizedTree::Node(identity, ancestor, shade, value, left, right), context: SizedContext::Left(a, gp, color, cached, sibling, up),
                                        focus: focus, path: path
                                    });
                                    have sized_plug(state.context, state.model) == sized_flip_result(old(state.chain), old(state.model)) by close();
                                    step();
                                },
                                SizedContext::Right(a, gp, color, cached, sibling, up) => {
                                    have parent == a by {
                                        rewrite(parent, ancestor);
                                        rewrite(ancestor, sized_context_parent(old(state.context), 0));
                                        rewrite(old(state.context), path.model);
                                        rewrite(path.model, ctx); rewrite(ctx, SizedContext::Right(a, gp, color, cached, sibling, up));
                                        reveal(sized_context_parent(SizedContext::Right(a, gp, color, cached, sibling, up), 0));
                                        rewrite(sized_context_parent(SizedContext::Right(a, gp, color, cached, sibling, up), 0), a); close();
                                    }
                                    have color_bit(color) == 1 by {
                                        reveal(sized_flip_black_boundary(SizedContext::Right(a, gp, color, cached, sibling, up)));
                                        rewrite(color_bit(color), sized_flip_black_boundary(SizedContext::Right(a, gp, color, cached, sibling, up)));
                                        rewrite(SizedContext::Right(a, gp, color, cached, sibling, up), ctx); close();
                                    }
                                    let { metadata: a_size, sibling: held_sibling, up: held_up } = unfold(path);
                                    have (a->__rb_parent_color & 1) == 1 by {
                                        rewrite((a->__rb_parent_color & 1), color_bit(color));
                                        rewrite(color_bit(color), 1); close();
                                    }
                                    step(); step(); step();
                                    unfold(loop_root);
                                    have root->rb_node == old(root->rb_node) by close();
                                    let path = fold(sized_context_at(node, root->rb_node, 0, value), { model: SizedContext::Right(a, gp, color, cached, sibling, up), metadata: a_size, sibling: held_sibling, up: held_up });
                                    have sized_value(focus.model) == value by {
                                        rewrite(focus.model, old(state.model));
                                        rewrite(old(state.model), SizedTree::Node(identity, ancestor, shade, value, left, right));
                                        reveal(sized_value(SizedTree::Node(identity, ancestor, shade, value, left, right)));
                                        rewrite(sized_value(SizedTree::Node(identity, ancestor, shade, value, left, right)), (value as int32)); close();
                                    }
                                    have sized_parent_is(focus.model, sized_context_parent(path.model, 0)) == 1 by {
                                        rewrite(focus.model, old(state.model));
                                        rewrite(old(state.model), SizedTree::Node(identity, ancestor, shade, value, left, right));
                                        reveal(sized_parent_is(SizedTree::Node(identity, ancestor, shade, value, left, right), sized_context_parent(path.model, 0)));
                                        rewrite(sized_parent_is(SizedTree::Node(identity, ancestor, shade, value, left, right), sized_context_parent(path.model, 0)), ((if ancestor == sized_context_parent(path.model, 0) { 1 } else { 0 }) as int32));
                                        rewrite(ancestor, sized_context_parent(old(state.context), 0));
                                        rewrite(old(state.context), ctx);
                                        rewrite(ctx, SizedContext::Right(a, gp, color, cached, sibling, up));
                                        rewrite(SizedContext::Right(a, gp, color, cached, sibling, up), path.model);
                                        close();
                                    }
                                    have sized_plug(path.model, focus.model) == sized_flip_result(old(state.chain), old(state.model)) by {
                                        rewrite(old(state.chain), SizedFlipChain::Stop(ctx));
                                        reveal(sized_flip_result(SizedFlipChain::Stop(ctx), old(state.model)));
                                        rewrite(sized_flip_result(SizedFlipChain::Stop(ctx), old(state.model)), sized_plug(ctx, old(state.model)));
                                        rewrite(focus.model, old(state.model));
                                        rewrite(path.model, SizedContext::Right(a, gp, color, cached, sibling, up)); rewrite(SizedContext::Right(a, gp, color, cached, sibling, up), ctx); close();
                                    }
                                    have ancestor == sized_context_parent(SizedContext::Right(a, gp, color, cached, sibling, up), 0) by {
                                        rewrite(ancestor, parent);
                                        reveal(sized_context_parent(SizedContext::Right(a, gp, color, cached, sibling, up), 0));
                                        rewrite(sized_context_parent(SizedContext::Right(a, gp, color, cached, sibling, up), 0), a); close();
                                    }
                                    let state = fold(flip_boundary_frame(root), {
                                        root_node: old(root->rb_node), chain: old(state.chain), model: SizedTree::Node(identity, ancestor, shade, value, left, right), context: SizedContext::Right(a, gp, color, cached, sibling, up),
                                        focus: focus, path: path
                                    });
                                    have sized_plug(state.context, state.model) == sized_flip_result(old(state.chain), old(state.model)) by close();
                                    step();
                                },
                            }
                        },
                    }
                }
            }
            match state.model {
                SizedTree::Empty => { unfold(state); close(); },
                SizedTree::Node(stopped_node, stopped_parent, stopped_shade, stopped_value, stopped_left, stopped_right) => {
                    let { focus: focus, path: path } = unfold(state);
                    have root->rb_node == old(root->rb_node) by close();
                    have focus.model == SizedTree::Node(stopped_node, stopped_parent, stopped_shade, stopped_value, stopped_left, stopped_right) by close();
                    have sized_value(focus.model) == stopped_value by {
                        rewrite(focus.model, SizedTree::Node(stopped_node, stopped_parent, stopped_shade, stopped_value, stopped_left, stopped_right));
                        reveal(sized_value(SizedTree::Node(stopped_node, stopped_parent, stopped_shade, stopped_value, stopped_left, stopped_right)));
                        rewrite(sized_value(SizedTree::Node(stopped_node, stopped_parent, stopped_shade, stopped_value, stopped_left, stopped_right)), (stopped_value as int32));
                        close();
                    }
                    have stopped_parent == sized_context_parent(path.model, 0) by close();
                    have sized_parent_is(focus.model, sized_context_parent(path.model, 0)) == 1 by {
                        rewrite(focus.model, SizedTree::Node(stopped_node, stopped_parent, stopped_shade, stopped_value, stopped_left, stopped_right));
                        reveal(sized_parent_is(SizedTree::Node(stopped_node, stopped_parent, stopped_shade, stopped_value, stopped_left, stopped_right), sized_context_parent(path.model, 0)));
                        rewrite(sized_parent_is(SizedTree::Node(stopped_node, stopped_parent, stopped_shade, stopped_value, stopped_left, stopped_right), sized_context_parent(path.model, 0)), ((if stopped_parent == sized_context_parent(path.model, 0) { 1 } else { 0 }) as int32));
                        rewrite(sized_context_parent(path.model, 0), stopped_parent);
                        close();
                    }
                    have sized_plug(path.model, focus.model) == sized_flip_result(old(state.chain), old(state.model)) by {
                        rewrite(path.model, at(region(78).entry, state.context));
                        rewrite(focus.model, at(region(78).entry, state.model));
                        close();
                    }
                    let root_link = fold(flip_boundary_root_link(root), { node: old(root->rb_node) });
                    let { whole: whole } = restore_sized_context(stopped_node, old(root->rb_node), 0, stopped_value, { path: path, sub: focus });
                    step_until(function.exit);
                    unfold(root_link);
                    have root->rb_node == old(root->rb_node) by close();
                    have whole.model == sized_flip_result(old(state.chain), old(state.model)) by close();
                    have sized_parent_is(whole.model, 0) == 1 by close();
                },
            }
        },
    }
}

void __rb_insert_augmented(struct rb_node* node, struct rb_root* root,
                         void (*augment_rotate)(struct rb_node*, struct rb_node*)) {
    consumes state: sized_flip_state(root);
    requires sized_flip_stopped(state.chain) == 1;
    requires sized_flip_allowed(state.chain) == 1;
    requires state.context == sized_flip_context(state.chain);
    requires node == sized_flip_node(state.model);
    requires sized_flip_color(state.model) == 0;
    requires node->rb_left != node;
    requires node->rb_right != node;
    produces root->rb_node;
    produces whole: sized_at(old(root->rb_node));
    ensures root->rb_node == old(root->rb_node);
    ensures whole.model == sized_flip_result(old(state.chain), old(state.model));
    ensures sized_parent_is(whole.model, 0) == 1;
} by {
    match state.model {
        SizedTree::Empty => { unfold(state); close(); },
        SizedTree::Node(node_id, parent, shade, value, left, right) => {
            let { focus: focus, path: path } = unfold(state);
            have parent == sized_context_parent(path.model, 0) by close();
            let boundary = fold(flip_boundary_frame(root), {
                root_node: root->rb_node,
                chain: old(state.chain),
                model: SizedTree::Node(node_id, parent, shade, value, left, right),
                context: path.model,
                focus: focus, path: path
            });
            let { whole: whole } = step(__rb_insert, { state: boundary });
            step_until(function.exit);
        },
    }
}

void rb_insert_augmented(struct rb_node* node, struct rb_root* root,
                         const struct rb_augment_callbacks* augment) {
    views augment->rotate;
    consumes state: sized_flip_state(root);
    requires sized_flip_stopped(state.chain) == 1;
    requires sized_flip_allowed(state.chain) == 1;
    requires state.context == sized_flip_context(state.chain);
    requires node == sized_flip_node(state.model);
    requires sized_flip_color(state.model) == 0;
    requires node->rb_left != node;
    requires node->rb_right != node;
    produces root->rb_node;
    produces whole: sized_at(old(root->rb_node));
    ensures root->rb_node == old(root->rb_node);
    ensures whole.model == sized_flip_result(old(state.chain), old(state.model));
    ensures sized_parent_is(whole.model, 0) == 1;
} by {
    have separate(state, memory(augment->rotate)) by close();
    let { whole: whole } = step(__rb_insert_augmented, { state: state });
}
