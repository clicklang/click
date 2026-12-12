verifying "inputs/lib/rbtree.c";
import "rbtree_postorder.click";

function rb_inorder_first(tree: RbTree) -> struct rb_node*
    decreases tree
{
    match tree {
        RbTree::Empty => 0,
        RbTree::Node(identity, parent, color, left, right) => match left {
            RbTree::Empty => identity,
            RbTree::Node(lid, lp, lc, ll, lr) => rb_inorder_first(left),
        },
    }
}

function rb_inorder_last(tree: RbTree) -> struct rb_node*
    decreases tree
{
    match tree {
        RbTree::Empty => 0,
        RbTree::Node(identity, parent, color, left, right) => match right {
            RbTree::Empty => identity,
            RbTree::Node(rid, rp, rc, rl, rr) => rb_inorder_last(right),
        },
    }
}

function ctx_is_left(ctx: Context) -> int32 {
    match ctx {
        Context::Top => 0,
        Context::Left(id, gp, c, sib, up) => 1,
        Context::Right(id, gp, c, sib, up) => 0,
    }
}

function ctx_is_right(ctx: Context) -> int32 {
    match ctx {
        Context::Top => 0,
        Context::Left(id, gp, c, sib, up) => 0,
        Context::Right(id, gp, c, sib, up) => 1,
    }
}

theorem rb_inorder_nonempty(tree: RbTree) {
    requires tree != RbTree::Empty;
    ensures rb_inorder(tree) != List::Nil by {
        match tree {
            RbTree::Empty => { close(); },
            RbTree::Node(id, p, c, l, r) => {
                rewrite(tree, RbTree::Node(id, p, c, l, r));
                reveal(rb_inorder(RbTree::Node(id, p, c, l, r)));
                apply(list_append_nonempty_right(rb_inorder(l), List::Cons(id, rb_inorder(r))));
                rewrite(rb_inorder(RbTree::Node(id, p, c, l, r)),
                    list::append(rb_inorder(l), List::Cons(id, rb_inorder(r))));
                close();
            },
        }
    }
}

theorem rb_inorder_first_is_head(tree: RbTree) {
    requires tree != RbTree::Empty;
    ensures rb_list_head_is(rb_inorder(tree), rb_inorder_first(tree)) == 1 by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => { close(); },
            RbTree::Node(id, p, c, l, r) => {
                reveal(rb_inorder(RbTree::Node(id, p, c, l, r)));
                match l {
                    RbTree::Empty => {
                        rewrite(l, RbTree::Empty);
                        reveal(rb_inorder(RbTree::Empty));
                        reveal(list::append(List::Nil, List::Cons(id, rb_inorder(r))));
                        reveal(rb_inorder_first(RbTree::Node(id, p, c, RbTree::Empty, r)));
                        have rb_inorder(RbTree::Node(id, p, c, RbTree::Empty, r)) == List::Cons(id, rb_inorder(r)) by {
                            rewrite(rb_inorder(RbTree::Node(id, p, c, RbTree::Empty, r)),
                                list::append(rb_inorder(RbTree::Empty), List::Cons(id, rb_inorder(r))));
                            rewrite(rb_inorder(RbTree::Empty), List::Nil);
                            close();
                        }
                        have rb_inorder_first(RbTree::Node(id, p, c, RbTree::Empty, r)) == id by close();
                        rewrite(rb_inorder(RbTree::Node(id, p, c, RbTree::Empty, r)), List::Cons(id, rb_inorder(r)));
                        rewrite(rb_inorder_first(RbTree::Node(id, p, c, RbTree::Empty, r)), id);
                        reveal(rb_list_head_is(List::Cons(id, rb_inorder(r)), id));
                        close();
                    },
                    RbTree::Node(lid, lp, lc, ll, lr) => {
                        have l != RbTree::Empty by close();
                        apply(ih(l));
                        apply(rb_inorder_nonempty(l));
                        apply(list_head_append_left(rb_inorder(l), List::Cons(id, rb_inorder(r)), rb_inorder_first(l)));
                        reveal(rb_inorder_first(RbTree::Node(id, p, c, RbTree::Node(lid, lp, lc, ll, lr), r)));
                        have rb_inorder_first(RbTree::Node(id, p, c, l, r)) == rb_inorder_first(l) by {
                            rewrite(l, RbTree::Node(lid, lp, lc, ll, lr));
                            close();
                        }
                        rewrite(rb_inorder(RbTree::Node(id, p, c, l, r)),
                            list::append(rb_inorder(l), List::Cons(id, rb_inorder(r))));
                        rewrite(rb_inorder_first(RbTree::Node(id, p, c, l, r)), rb_inorder_first(l));
                        close();
                    },
                }
            },
        }
    }
}

theorem rb_inorder_last_is_end(tree: RbTree) {
    requires tree != RbTree::Empty;
    ensures rb_list_ends_with(rb_inorder(tree), rb_inorder_last(tree)) == 1 by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => { close(); },
            RbTree::Node(id, p, c, l, r) => {
                reveal(rb_inorder(RbTree::Node(id, p, c, l, r)));
                match r {
                    RbTree::Empty => {
                        rewrite(r, RbTree::Empty);
                        reveal(rb_inorder(RbTree::Empty));
                        reveal(rb_inorder_last(RbTree::Node(id, p, c, l, RbTree::Empty)));
                        have rb_list_ends_with(List::Cons(id, List::Nil), id) == 1 by {
                            reveal(rb_list_ends_with(List::Cons(id, List::Nil), id));
                            close();
                        }
                        apply(list_ends_with_append_right(rb_inorder(l), List::Cons(id, List::Nil), id));
                        have rb_inorder(RbTree::Node(id, p, c, l, RbTree::Empty))
                            == list::append(rb_inorder(l), List::Cons(id, List::Nil)) by {
                            rewrite(rb_inorder(RbTree::Node(id, p, c, l, RbTree::Empty)),
                                list::append(rb_inorder(l), List::Cons(id, rb_inorder(RbTree::Empty))));
                            rewrite(rb_inorder(RbTree::Empty), List::Nil);
                            close();
                        }
                        have rb_inorder_last(RbTree::Node(id, p, c, l, RbTree::Empty)) == id by close();
                        rewrite(rb_inorder(RbTree::Node(id, p, c, l, RbTree::Empty)),
                            list::append(rb_inorder(l), List::Cons(id, List::Nil)));
                        rewrite(rb_inorder_last(RbTree::Node(id, p, c, l, RbTree::Empty)), id);
                        close();
                    },
                    RbTree::Node(rid, rp, rc, rl, rr) => {
                        have r != RbTree::Empty by close();
                        apply(ih(r));
                        apply(rb_inorder_nonempty(r));
                        have rb_list_ends_with(List::Cons(id, rb_inorder(r)), rb_inorder_last(r)) == 1 by {
                            match rb_inorder(r) {
                                List::Nil => { close(); },
                                List::Cons(rh, rt) => {
                                    rewrite(rb_inorder(r), List::Cons(rh, rt));
                                    reveal(rb_list_ends_with(List::Cons(id, List::Cons(rh, rt)), rb_inorder_last(r)));
                                    rewrite(rb_list_ends_with(List::Cons(id, List::Cons(rh, rt)), rb_inorder_last(r)),
                                        rb_list_ends_with(List::Cons(rh, rt), rb_inorder_last(r)));
                                    rewrite(List::Cons(rh, rt), rb_inorder(r));
                                    close();
                                },
                            }
                        }
                        apply(list_ends_with_append_right(rb_inorder(l), List::Cons(id, rb_inorder(r)), rb_inorder_last(r)));
                        reveal(rb_inorder_last(RbTree::Node(id, p, c, l, RbTree::Node(rid, rp, rc, rl, rr))));
                        have rb_inorder_last(RbTree::Node(id, p, c, l, r)) == rb_inorder_last(r) by {
                            rewrite(r, RbTree::Node(rid, rp, rc, rl, rr));
                            close();
                        }
                        rewrite(rb_inorder(RbTree::Node(id, p, c, l, r)),
                            list::append(rb_inorder(l), List::Cons(id, rb_inorder(r))));
                        rewrite(rb_inorder_last(RbTree::Node(id, p, c, l, r)), rb_inorder_last(r));
                        close();
                    },
                }
            },
        }
    }
}

theorem list_adjacent_cons(h: struct rb_node*, xs: List<struct rb_node*>, a: struct rb_node*, b: struct rb_node*) {
    requires rb_list_adjacent(xs, a, b) == 1;
    ensures rb_list_adjacent(List::Cons(h, xs), a, b) == 1 by {
        match xs {
            List::Nil => {
                have rb_list_adjacent(List::Nil, a, b) == 1 by {
                    rewrite(List::Nil, xs);
                    close();
                }
                reveal(rb_list_adjacent(List::Nil, a, b));
                close();
            },
            List::Cons(next, rest) => {
                have rb_list_adjacent(List::Cons(next, rest), a, b) == 1 by {
                    rewrite(List::Cons(next, rest), xs);
                    close();
                }
                rewrite(xs, List::Cons(next, rest));
                reveal(rb_list_adjacent(List::Cons(h, List::Cons(next, rest)), a, b));
                rewrite(rb_list_adjacent(List::Cons(h, List::Cons(next, rest)), a, b),
                    if h == a { if next == b { 1 } else { rb_list_adjacent(List::Cons(next, rest), a, b) } } else { rb_list_adjacent(List::Cons(next, rest), a, b) });
                if h == a {
                    if next == b { close(); } else { close(); }
                } else {
                    close();
                }
            },
        }
    }
}

theorem rb_inorder_adjacent_plug(ctx: Context, sub: RbTree, a: struct rb_node*, b: struct rb_node*) {
    requires rb_list_adjacent(rb_inorder(sub), a, b) == 1;
    ensures rb_list_adjacent(rb_inorder(plug(ctx, sub)), a, b) == 1 by {
        let ih = induct(ctx);
        match ctx {
            Context::Top => {
                reveal(plug(Context::Top, sub));
                rewrite(plug(Context::Top, sub), sub);
                close();
            },
            Context::Left(id, gp, c, sib, up) => {
                have rb_list_adjacent(rb_inorder(RbTree::Node(id, gp, c, sub, sib)), a, b) == 1 by {
                    reveal(rb_inorder(RbTree::Node(id, gp, c, sub, sib)));
                    apply(list_adjacent_append_left(rb_inorder(sub), List::Cons(id, rb_inorder(sib)), a, b));
                    rewrite(rb_inorder(RbTree::Node(id, gp, c, sub, sib)),
                        list::append(rb_inorder(sub), List::Cons(id, rb_inorder(sib))));
                    close();
                }
                apply(ih(up, RbTree::Node(id, gp, c, sub, sib), a, b));
                reveal(plug(Context::Left(id, gp, c, sib, up), sub));
                rewrite(plug(Context::Left(id, gp, c, sib, up), sub), plug(up, RbTree::Node(id, gp, c, sub, sib)));
                close();
            },
            Context::Right(id, gp, c, sib, up) => {
                have rb_list_adjacent(rb_inorder(RbTree::Node(id, gp, c, sib, sub)), a, b) == 1 by {
                    reveal(rb_inorder(RbTree::Node(id, gp, c, sib, sub)));
                    apply(list_adjacent_cons(id, rb_inorder(sub), a, b));
                    apply(list_adjacent_append_right(rb_inorder(sib), List::Cons(id, rb_inorder(sub)), a, b));
                    rewrite(rb_inorder(RbTree::Node(id, gp, c, sib, sub)),
                        list::append(rb_inorder(sib), List::Cons(id, rb_inorder(sub))));
                    close();
                }
                apply(ih(up, RbTree::Node(id, gp, c, sib, sub), a, b));
                reveal(plug(Context::Right(id, gp, c, sib, up), sub));
                rewrite(plug(Context::Right(id, gp, c, sib, up), sub), plug(up, RbTree::Node(id, gp, c, sib, sub)));
                close();
            },
        }
    }
}

theorem rb_inorder_adjacent_right_first(up: Context, a: struct rb_node*, p: struct rb_node*, c: Color, l: RbTree, r: RbTree, b: struct rb_node*) {
    requires rb_list_head_is(rb_inorder(r), b) == 1;
    ensures rb_list_adjacent(rb_inorder(plug(up, RbTree::Node(a, p, c, l, r))), a, b) == 1 by {
        have rb_list_adjacent(List::Cons(a, rb_inorder(r)), a, b) == 1 by {
            match rb_inorder(r) {
                List::Nil => {
                    have rb_list_head_is(List::Nil, b) == 1 by {
                        rewrite(List::Nil, rb_inorder(r));
                        close();
                    }
                    reveal(rb_list_head_is(List::Nil, b));
                    close();
                },
                List::Cons(rh, rt) => {
                    have rb_list_head_is(List::Cons(rh, rt), b) == 1 by {
                        rewrite(List::Cons(rh, rt), rb_inorder(r));
                        close();
                    }
                    rewrite(rb_inorder(r), List::Cons(rh, rt));
                    reveal(rb_list_head_is(List::Cons(rh, rt), b));
                    have rh == b by {
                        if rh == b { close(); } else {
                            have (if rh == b { 1 } else { 0 }) == 0 by close();
                            have rb_list_head_is(List::Cons(rh, rt), b) == 0 by {
                                rewrite(rb_list_head_is(List::Cons(rh, rt), b), if rh == b { 1 } else { 0 });
                                close();
                            }
                            close();
                        }
                    }
                    reveal(rb_list_adjacent(List::Cons(a, List::Cons(rh, rt)), a, b));
                    rewrite(rb_list_adjacent(List::Cons(a, List::Cons(rh, rt)), a, b),
                        if a == a { if rh == b { 1 } else { rb_list_adjacent(List::Cons(rh, rt), a, b) } } else { rb_list_adjacent(List::Cons(rh, rt), a, b) });
                    close();
                },
            }
        }
        have rb_list_adjacent(rb_inorder(RbTree::Node(a, p, c, l, r)), a, b) == 1 by {
            reveal(rb_inorder(RbTree::Node(a, p, c, l, r)));
            apply(list_adjacent_append_right(rb_inorder(l), List::Cons(a, rb_inorder(r)), a, b));
            rewrite(rb_inorder(RbTree::Node(a, p, c, l, r)),
                list::append(rb_inorder(l), List::Cons(a, rb_inorder(r))));
            close();
        }
        apply(rb_inorder_adjacent_plug(up, RbTree::Node(a, p, c, l, r), a, b));
        close();
    }
}

theorem rb_inorder_adjacent_left_last(up: Context, b: struct rb_node*, p: struct rb_node*, c: Color, l: RbTree, r: RbTree, a: struct rb_node*) {
    requires rb_list_ends_with(rb_inorder(l), a) == 1;
    ensures rb_list_adjacent(rb_inorder(plug(up, RbTree::Node(b, p, c, l, r))), a, b) == 1 by {
        have rb_list_head_is(List::Cons(b, rb_inorder(r)), b) == 1 by {
            reveal(rb_list_head_is(List::Cons(b, rb_inorder(r)), b));
            close();
        }
        apply(list_adjacent_boundary(rb_inorder(l), List::Cons(b, rb_inorder(r)), a, b));
        have rb_list_adjacent(rb_inorder(RbTree::Node(b, p, c, l, r)), a, b) == 1 by {
            reveal(rb_inorder(RbTree::Node(b, p, c, l, r)));
            rewrite(rb_inorder(RbTree::Node(b, p, c, l, r)),
                list::append(rb_inorder(l), List::Cons(b, rb_inorder(r))));
            close();
        }
        apply(rb_inorder_adjacent_plug(up, RbTree::Node(b, p, c, l, r), a, b));
        close();
    }
}

struct rb_node* rb_first(const struct rb_root* root) {
    consumes root->rb_node;
    consumes t: rb_at(root->rb_node);
    requires root != 0;
    requires rb_ctx_linked(t.model, Context::Top) == 1;
    produces ctx: ctx_at(result, root);
    produces sub: rb_at(result);
    ensures plug(ctx.model, sub.model) == old(t.model);
    ensures rb_ctx_linked(sub.model, ctx.model) == 1;
    ensures rb_left(sub.model) == RbTree::Empty;
    ensures result == rb_inorder_first(old(t.model));
    ensures old(t.model) != RbTree::Empty implies
        rb_list_head_is(rb_inorder(old(t.model)), result) == 1;
} by {
    step();
    step();
    match t.model {
        RbTree::Empty => {
            unfold(t);
            let sub = fold(rb_at(n), { model: RbTree::Empty });
            let ctx = fold(ctx_at(n, root), { model: Context::Top });
            have rb_left(sub.model) == RbTree::Empty by {
                rewrite(sub.model, RbTree::Empty);
                reveal(rb_left(RbTree::Empty));
                close();
            }
            have plug(ctx.model, sub.model) == old(t.model) by {
                rewrite(ctx.model, Context::Top);
                reveal(plug(Context::Top, sub.model));
                rewrite(plug(Context::Top, sub.model), sub.model);
                rewrite(sub.model, RbTree::Empty);
                close();
            }
            have rb_ctx_linked(sub.model, ctx.model) == 1 by {
                rewrite(sub.model, RbTree::Empty);
                reveal(rb_ctx_linked(RbTree::Empty, ctx.model));
                close();
            }
            have n == rb_inorder_first(old(t.model)) by {
                rewrite(old(t.model), RbTree::Empty);
                reveal(rb_inorder_first(RbTree::Empty));
                close();
            }
            step_until(function.exit);
            close();
        },
        RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r) => {
            let { left: el, right: er } = unfold(t);
            let t = fold(rb_at(n), {
                model: old(t.model),
                left: el, right: er
            });
            let ctx = fold(ctx_at(n, root), { model: Context::Top });
            have plug(ctx.model, t.model) == old(t.model) by {
                rewrite(ctx.model, Context::Top);
                reveal(plug(Context::Top, t.model));
                close();
            }
            have t.model != RbTree::Empty by close();
            have n != 0 by close();
            branch { true => { close(); } false => {} }
            loop {
                owns ctx: ctx_at(n, root);
                owns t: rb_at(n);
                decreases t;
                invariant t.model != RbTree::Empty;
                invariant rb_ctx_linked(t.model, ctx.model) == 1;
                invariant plug(ctx.model, t.model) == old(t.model);
                invariant rb_inorder_first(t.model) == rb_inorder_first(old(t.model));

                initialize by close();
                maintain by {
                    match t.model {
                        RbTree::Empty => { close(); },
                        RbTree::Node(id, p, col, lm, rm) => {
                            have ctx_node_is(ctx.model, p) == 1 by {
                                apply(rb_ctx_linked_node(id, p, col, lm, rm, ctx.model));
                                rewrite(ctx_node_is(ctx.model, p), rb_ctx_linked(RbTree::Node(id, p, col, lm, rm), ctx.model));
                                rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                                close();
                            }
                            apply(ctx_reroot_matches_self(ctx.model, p));
                            have plug(Context::Left(id, p, col, rm, ctx.model), lm) == old(t.model) by {
                                reveal(plug(Context::Left(id, p, col, rm, ctx.model), lm));
                                rewrite(plug(Context::Left(id, p, col, rm, ctx.model), lm),
                                    plug(ctx.model, RbTree::Node(id, p, col, lm, rm)));
                                rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                                close();
                            }
                            let { left: l, right: r } = unfold(t);
                            match lm {
                                RbTree::Empty => {
                                    unfold(l);
                                    close();
                                },
                                RbTree::Node(lid, lp, lc, ll, lr) => {
                                    have lp == n by {
                                        apply(rb_parent_is_node_eq(lid, lp, lc, ll, lr, n));
                                        close();
                                    }
                                    have plug(Context::Left(n, p, col, rm, ctx.model), lm) == old(t.model) by {
                                        rewrite(n, id);
                                        close();
                                    }
                                    have rb_inorder_first(lm) == rb_inorder_first(old(t.model)) by {
                                        reveal(rb_inorder_first(RbTree::Node(id, p, col, RbTree::Node(lid, lp, lc, ll, lr), rm)));
                                        have rb_inorder_first(RbTree::Node(id, p, col, lm, rm)) == rb_inorder_first(lm) by {
                                            rewrite(lm, RbTree::Node(lid, lp, lc, ll, lr));
                                            close();
                                        }
                                        rewrite(rb_inorder_first(lm), rb_inorder_first(RbTree::Node(id, p, col, lm, rm)));
                                        rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                                        close();
                                    }
                                    have rb_ctx_linked(lm, Context::Left(n, p, col, rm, ctx.model)) == 1 by {
                                        rewrite(lm, RbTree::Node(lid, lp, lc, ll, lr));
                                        apply(rb_ctx_linked_node(lid, lp, lc, ll, lr, Context::Left(n, p, col, rm, ctx.model)));
                                        rewrite(rb_ctx_linked(RbTree::Node(lid, lp, lc, ll, lr), Context::Left(n, p, col, rm, ctx.model)),
                                            ctx_node_is(Context::Left(n, p, col, rm, ctx.model), lp));
                                        reveal(ctx_node_is(Context::Left(n, p, col, rm, ctx.model), lp));
                                        rewrite(ctx_node_is(Context::Left(n, p, col, rm, ctx.model), lp),
                                            if lp == n { 1 } else { 0 });
                                        close();
                                    }
                                    let frame = fold(ctx_at(n->rb_left, root), {
                                        model: Context::Left(n, p, col, rm, ctx.model),
                                        sibling: r, up: ctx
                                    });
                                    step();
                                },
                            }
                        },
                    }
                }
            }
            match t.model {
                RbTree::Empty => { close(); },
                RbTree::Node(id, p, col, lm, rm) => {
                    have plug(ctx.model, RbTree::Node(id, p, col, lm, rm)) == old(t.model) by {
                        rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                        close();
                    }
                    let { left: l, right: r } = unfold(t);
                    have rb_left(RbTree::Node(id, p, col, lm, rm)) == lm by {
                        reveal(rb_left(RbTree::Node(id, p, col, lm, rm)));
                        close();
                    }
                    have n == rb_inorder_first(old(t.model)) by {
                        have lm == RbTree::Empty by close();
                        reveal(rb_inorder_first(RbTree::Node(id, p, col, RbTree::Empty, rm)));
                        have rb_inorder_first(RbTree::Node(id, p, col, lm, rm)) == id by {
                            rewrite(lm, RbTree::Empty);
                            close();
                        }
                        rewrite(n, id);
                        rewrite(id, rb_inorder_first(RbTree::Node(id, p, col, lm, rm)));
                        rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                        close();
                    }
                    let sub = fold(rb_at(n), {
                        model: RbTree::Node(id, p, col, lm, rm),
                        left: l, right: r
                    });
                    have rb_left(sub.model) == RbTree::Empty by {
                        rewrite(sub.model, RbTree::Node(id, p, col, lm, rm));
                        rewrite(rb_left(RbTree::Node(id, p, col, lm, rm)), lm);
                        close();
                    }
                    have plug(ctx.model, sub.model) == old(t.model) by {
                        rewrite(sub.model, RbTree::Node(id, p, col, lm, rm));
                        close();
                    }
                    have rb_ctx_linked(sub.model, ctx.model) == 1 by {
                        rewrite(sub.model, RbTree::Node(id, p, col, lm, rm));
                        rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                        close();
                    }
                    apply(rb_inorder_first_is_head(old(t.model)));
                    have rb_list_head_is(rb_inorder(old(t.model)), n) == 1 by {
                        rewrite(n, rb_inorder_first(old(t.model)));
                        close();
                    }
                    step();
                    close();
                },
            }
        },
    }
}

struct rb_node* rb_last(const struct rb_root* root) {
    consumes root->rb_node;
    consumes t: rb_at(root->rb_node);
    requires root != 0;
    requires rb_ctx_linked(t.model, Context::Top) == 1;
    produces ctx: ctx_at(result, root);
    produces sub: rb_at(result);
    ensures plug(ctx.model, sub.model) == old(t.model);
    ensures rb_ctx_linked(sub.model, ctx.model) == 1;
    ensures rb_right(sub.model) == RbTree::Empty;
    ensures result == rb_inorder_last(old(t.model));
    ensures old(t.model) != RbTree::Empty implies
        rb_list_ends_with(rb_inorder(old(t.model)), result) == 1;
} by {
    step();
    step();
    match t.model {
        RbTree::Empty => {
            unfold(t);
            let sub = fold(rb_at(n), { model: RbTree::Empty });
            let ctx = fold(ctx_at(n, root), { model: Context::Top });
            have rb_right(sub.model) == RbTree::Empty by {
                rewrite(sub.model, RbTree::Empty);
                reveal(rb_right(RbTree::Empty));
                close();
            }
            have plug(ctx.model, sub.model) == old(t.model) by {
                rewrite(ctx.model, Context::Top);
                reveal(plug(Context::Top, sub.model));
                rewrite(plug(Context::Top, sub.model), sub.model);
                rewrite(sub.model, RbTree::Empty);
                close();
            }
            have rb_ctx_linked(sub.model, ctx.model) == 1 by {
                rewrite(sub.model, RbTree::Empty);
                reveal(rb_ctx_linked(RbTree::Empty, ctx.model));
                close();
            }
            have n == rb_inorder_last(old(t.model)) by {
                rewrite(old(t.model), RbTree::Empty);
                reveal(rb_inorder_last(RbTree::Empty));
                close();
            }
            step_until(function.exit);
            close();
        },
        RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r) => {
            let { left: el, right: er } = unfold(t);
            let t = fold(rb_at(n), {
                model: old(t.model),
                left: el, right: er
            });
            let ctx = fold(ctx_at(n, root), { model: Context::Top });
            have plug(ctx.model, t.model) == old(t.model) by {
                rewrite(ctx.model, Context::Top);
                reveal(plug(Context::Top, t.model));
                close();
            }
            have t.model != RbTree::Empty by close();
            have n != 0 by close();
            branch { true => { close(); } false => {} }
            loop {
                owns ctx: ctx_at(n, root);
                owns t: rb_at(n);
                decreases t;
                invariant t.model != RbTree::Empty;
                invariant rb_ctx_linked(t.model, ctx.model) == 1;
                invariant plug(ctx.model, t.model) == old(t.model);
                invariant rb_inorder_last(t.model) == rb_inorder_last(old(t.model));

                initialize by close();
                maintain by {
                    match t.model {
                        RbTree::Empty => { close(); },
                        RbTree::Node(id, p, col, lm, rm) => {
                            have ctx_node_is(ctx.model, p) == 1 by {
                                apply(rb_ctx_linked_node(id, p, col, lm, rm, ctx.model));
                                rewrite(ctx_node_is(ctx.model, p), rb_ctx_linked(RbTree::Node(id, p, col, lm, rm), ctx.model));
                                rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                                close();
                            }
                            apply(ctx_reroot_matches_self(ctx.model, p));
                            have plug(Context::Right(id, p, col, lm, ctx.model), rm) == old(t.model) by {
                                reveal(plug(Context::Right(id, p, col, lm, ctx.model), rm));
                                rewrite(plug(Context::Right(id, p, col, lm, ctx.model), rm),
                                    plug(ctx.model, RbTree::Node(id, p, col, lm, rm)));
                                rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                                close();
                            }
                            let { left: l, right: r } = unfold(t);
                            match rm {
                                RbTree::Empty => {
                                    unfold(r);
                                    close();
                                },
                                RbTree::Node(rid, rp, rc, rl, rr) => {
                                    have rp == n by {
                                        apply(rb_parent_is_node_eq(rid, rp, rc, rl, rr, n));
                                        close();
                                    }
                                    have plug(Context::Right(n, p, col, lm, ctx.model), rm) == old(t.model) by {
                                        rewrite(n, id);
                                        close();
                                    }
                                    have rb_inorder_last(rm) == rb_inorder_last(old(t.model)) by {
                                        reveal(rb_inorder_last(RbTree::Node(id, p, col, lm, RbTree::Node(rid, rp, rc, rl, rr))));
                                        have rb_inorder_last(RbTree::Node(id, p, col, lm, rm)) == rb_inorder_last(rm) by {
                                            rewrite(rm, RbTree::Node(rid, rp, rc, rl, rr));
                                            close();
                                        }
                                        rewrite(rb_inorder_last(rm), rb_inorder_last(RbTree::Node(id, p, col, lm, rm)));
                                        rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                                        close();
                                    }
                                    have rb_ctx_linked(rm, Context::Right(n, p, col, lm, ctx.model)) == 1 by {
                                        rewrite(rm, RbTree::Node(rid, rp, rc, rl, rr));
                                        apply(rb_ctx_linked_node(rid, rp, rc, rl, rr, Context::Right(n, p, col, lm, ctx.model)));
                                        rewrite(rb_ctx_linked(RbTree::Node(rid, rp, rc, rl, rr), Context::Right(n, p, col, lm, ctx.model)),
                                            ctx_node_is(Context::Right(n, p, col, lm, ctx.model), rp));
                                        reveal(ctx_node_is(Context::Right(n, p, col, lm, ctx.model), rp));
                                        rewrite(ctx_node_is(Context::Right(n, p, col, lm, ctx.model), rp),
                                            if rp == n { 1 } else { 0 });
                                        close();
                                    }
                                    let frame = fold(ctx_at(n->rb_right, root), {
                                        model: Context::Right(n, p, col, lm, ctx.model),
                                        sibling: l, up: ctx
                                    });
                                    step();
                                },
                            }
                        },
                    }
                }
            }
            match t.model {
                RbTree::Empty => { close(); },
                RbTree::Node(id, p, col, lm, rm) => {
                    have plug(ctx.model, RbTree::Node(id, p, col, lm, rm)) == old(t.model) by {
                        rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                        close();
                    }
                    let { left: l, right: r } = unfold(t);
                    have rb_right(RbTree::Node(id, p, col, lm, rm)) == rm by {
                        reveal(rb_right(RbTree::Node(id, p, col, lm, rm)));
                        close();
                    }
                    have n == rb_inorder_last(old(t.model)) by {
                        have rm == RbTree::Empty by close();
                        reveal(rb_inorder_last(RbTree::Node(id, p, col, lm, RbTree::Empty)));
                        have rb_inorder_last(RbTree::Node(id, p, col, lm, rm)) == id by {
                            rewrite(rm, RbTree::Empty);
                            close();
                        }
                        rewrite(n, id);
                        rewrite(id, rb_inorder_last(RbTree::Node(id, p, col, lm, rm)));
                        rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                        close();
                    }
                    let sub = fold(rb_at(n), {
                        model: RbTree::Node(id, p, col, lm, rm),
                        left: l, right: r
                    });
                    have rb_right(sub.model) == RbTree::Empty by {
                        rewrite(sub.model, RbTree::Node(id, p, col, lm, rm));
                        rewrite(rb_right(RbTree::Node(id, p, col, lm, rm)), rm);
                        close();
                    }
                    have plug(ctx.model, sub.model) == old(t.model) by {
                        rewrite(sub.model, RbTree::Node(id, p, col, lm, rm));
                        close();
                    }
                    have rb_ctx_linked(sub.model, ctx.model) == 1 by {
                        rewrite(sub.model, RbTree::Node(id, p, col, lm, rm));
                        rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                        close();
                    }
                    apply(rb_inorder_last_is_end(old(t.model)));
                    have rb_list_ends_with(rb_inorder(old(t.model)), n) == 1 by {
                        rewrite(n, rb_inorder_last(old(t.model)));
                        close();
                    }
                    step();
                    close();
                },
            }
        },
    }
}

theorem rb_parent_is_from_ctx_left(tree: RbTree, pid: struct rb_node*, gp: struct rb_node*, pcol: Color, sib: RbTree, up: Context) {
    requires rb_ctx_linked(tree, Context::Left(pid, gp, pcol, sib, up)) == 1;
    ensures rb_parent_is(tree, pid) == 1 by {
        match tree {
            RbTree::Empty => {
                rewrite(tree, RbTree::Empty);
                reveal(rb_parent_is(RbTree::Empty, pid));
                close();
            },
            RbTree::Node(tid, tp, tc, tl, tr) => {
                have ctx_node_is(Context::Left(pid, gp, pcol, sib, up), tp) == 1 by {
                    apply(rb_ctx_linked_node(tid, tp, tc, tl, tr, Context::Left(pid, gp, pcol, sib, up)));
                    rewrite(ctx_node_is(Context::Left(pid, gp, pcol, sib, up), tp),
                        rb_ctx_linked(RbTree::Node(tid, tp, tc, tl, tr), Context::Left(pid, gp, pcol, sib, up)));
                    rewrite(RbTree::Node(tid, tp, tc, tl, tr), tree);
                    close();
                }
                apply(ctx_node_is_left_eq(pid, gp, pcol, sib, up, tp));
                rewrite(tree, RbTree::Node(tid, tp, tc, tl, tr));
                reveal(rb_parent_is(RbTree::Node(tid, tp, tc, tl, tr), pid));
                rewrite(rb_parent_is(RbTree::Node(tid, tp, tc, tl, tr), pid),
                    if tp == pid { 1 } else { 0 });
                close();
            },
        }
    }
}

theorem rb_parent_is_from_ctx_right(tree: RbTree, pid: struct rb_node*, gp: struct rb_node*, pcol: Color, sib: RbTree, up: Context) {
    requires rb_ctx_linked(tree, Context::Right(pid, gp, pcol, sib, up)) == 1;
    ensures rb_parent_is(tree, pid) == 1 by {
        match tree {
            RbTree::Empty => {
                rewrite(tree, RbTree::Empty);
                reveal(rb_parent_is(RbTree::Empty, pid));
                close();
            },
            RbTree::Node(tid, tp, tc, tl, tr) => {
                have ctx_node_is(Context::Right(pid, gp, pcol, sib, up), tp) == 1 by {
                    apply(rb_ctx_linked_node(tid, tp, tc, tl, tr, Context::Right(pid, gp, pcol, sib, up)));
                    rewrite(ctx_node_is(Context::Right(pid, gp, pcol, sib, up), tp),
                        rb_ctx_linked(RbTree::Node(tid, tp, tc, tl, tr), Context::Right(pid, gp, pcol, sib, up)));
                    rewrite(RbTree::Node(tid, tp, tc, tl, tr), tree);
                    close();
                }
                apply(ctx_node_is_right_eq(pid, gp, pcol, sib, up, tp));
                rewrite(tree, RbTree::Node(tid, tp, tc, tl, tr));
                reveal(rb_parent_is(RbTree::Node(tid, tp, tc, tl, tr), pid));
                rewrite(rb_parent_is(RbTree::Node(tid, tp, tc, tl, tr), pid),
                    if tp == pid { 1 } else { 0 });
                close();
            },
        }
    }
}

struct rb_node* rb_next(const struct rb_node* node) {
    consumes c: node_ctx_at(node);
    consumes t: rb_at(node);
    requires t.model != RbTree::Empty;
    requires rb_ctx_linked(t.model, c.model) == 1;
    produces ctx: node_ctx_at(result);
    produces sub: rb_at(result);
    produces rest: rb_remainder_at(result);
    ensures result != 0 implies
        plug(ctx.model, sub.model) == plug(old(c.model), old(t.model));
    ensures result != 0 implies rb_ctx_linked(sub.model, ctx.model) == 1;
    ensures result != 0 implies
        rb_list_adjacent(rb_inorder(plug(old(c.model), old(t.model))), old(node), result) == 1;
    ensures result == 0 implies
        rb_remainder_tree(rest.model) == plug(old(c.model), old(t.model));
    ensures result == 0 implies
        rb_list_ends_with(rb_inorder(plug(old(c.model), old(t.model))), old(node)) == 1;
} by {
    step();
    match t.model {
        RbTree::Empty => { close(); },
        RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r) => {
            have ctx_node_is(c.model, entry_p) == 1 by {
                apply(rb_ctx_linked_node(entry_id, entry_p, entry_col, entry_l, entry_r, c.model));
                rewrite(ctx_node_is(c.model, entry_p),
                    rb_ctx_linked(RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r), c.model));
                rewrite(RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r), t.model);
                close();
            }
            apply(ctx_reroot_matches_self(c.model, entry_p));
            let { left: el, right: er } = unfold(t);
            have (node->__rb_parent_color & ~3) == address(entry_p) by deduce(
                aligned(entry_p, 8),
                node->__rb_parent_color == address(entry_p) + (node->__rb_parent_color & 1)
            );
            match c.model ensuring {
                owns c: node_ctx_at(node);
                fact c.model == old(c.model);
                fact address(entry_p) != address(node);
            } {
                Context::Top => {
                    have ctx_node_is(Context::Top, entry_p) == 1 by {
                        rewrite(Context::Top, c.model);
                        close();
                    }
                    apply(ctx_node_is_top_eq(entry_p));
                    have address(entry_p) != address(node) by close();
                },
                Context::Left(pid, gp, pcol, sib, up) => {
                    have ctx_node_is(Context::Left(pid, gp, pcol, sib, up), entry_p) == 1 by {
                        rewrite(Context::Left(pid, gp, pcol, sib, up), c.model);
                        close();
                    }
                    apply(ctx_node_is_left_eq(pid, gp, pcol, sib, up, entry_p));
                    let { sibling: cs, up: cu } = unfold(c);
                    have separate(memory(node->__rb_parent_color), memory(pid->__rb_parent_color)) by close();
                    have address(entry_p) != address(node) by close();
                    let c = fold(node_ctx_at(node), {
                        model: Context::Left(pid, gp, pcol, sib, up),
                        sibling: cs, up: cu
                    });
                    have c.model == old(c.model) by {
                        rewrite(c.model, Context::Left(pid, gp, pcol, sib, up));
                        close();
                    }
                },
                Context::Right(pid, gp, pcol, sib, up) => {
                    have ctx_node_is(Context::Right(pid, gp, pcol, sib, up), entry_p) == 1 by {
                        rewrite(Context::Right(pid, gp, pcol, sib, up), c.model);
                        close();
                    }
                    apply(ctx_node_is_right_eq(pid, gp, pcol, sib, up, entry_p));
                    let { sibling: cs, up: cu } = unfold(c);
                    have separate(memory(node->__rb_parent_color), memory(pid->__rb_parent_color)) by close();
                    have address(entry_p) != address(node) by close();
                    let c = fold(node_ctx_at(node), {
                        model: Context::Right(pid, gp, pcol, sib, up),
                        sibling: cs, up: cu
                    });
                    have c.model == old(c.model) by {
                        rewrite(c.model, Context::Right(pid, gp, pcol, sib, up));
                        close();
                    }
                },
            }
            have (address(node) & ~3) == address(node) by deduce(aligned(node, 8));
            have node->__rb_parent_color != address(node) by {
                if node->__rb_parent_color == address(node) {
                    have (address(node) & ~3) == address(entry_p) by {
                        rewrite(address(node), node->__rb_parent_color);
                        close();
                    }
                    have address(entry_p) == address(node) by {
                        rewrite(address(node), address(node) & ~3);
                        close();
                    }
                    close();
                } else {
                    close();
                }
            }
            step();
            match entry_r {
                RbTree::Node(rid, rp, rcol, rl, rr) => {
                    have rp == node by {
                        apply(rb_parent_is_node_eq(rid, rp, rcol, rl, rr, node));
                        close();
                    }
                    let { left: r_l, right: r_r } = unfold(er);
                    have node->rb_right != 0 by close();
                    let t = fold(rb_at(node->rb_right), {
                        model: entry_r,
                        left: r_l, right: r_r
                    });
                    step();
                    step();
                    let ctx = fold(node_ctx_at(node->rb_right), {
                        model: Context::Right(node, entry_p, entry_col, entry_l, old(c.model)),
                        sibling: el, up: c
                    });
                    match ctx.model {
                        Context::Top => { close(); },
                        Context::Left(f_id, f_p, f_c, f_s, above) => { close(); },
                        Context::Right(f_id, f_p, f_c, f_s, above) => {
                            have above == old(c.model) by close();
                            have plug(above, RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r))
                                == plug(old(c.model), old(t.model)) by {
                                rewrite(above, old(c.model));
                                rewrite(RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r), old(t.model));
                                close();
                            }
                            have plug(ctx.model, t.model)
                                == plug(above, RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r)) by {
                                rewrite(ctx.model, Context::Right(node, entry_p, entry_col, entry_l, old(c.model)));
                                rewrite(node, entry_id);
                                rewrite(t.model, entry_r);
                                reveal(plug(Context::Right(entry_id, entry_p, entry_col, entry_l, old(c.model)), entry_r));
                                rewrite(plug(Context::Right(entry_id, entry_p, entry_col, entry_l, old(c.model)), entry_r),
                                    plug(old(c.model), RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r)));
                                rewrite(old(c.model), above);
                                close();
                            }
                            have rb_ctx_linked(t.model, ctx.model) == 1 by {
                                rewrite(t.model, entry_r);
                                rewrite(entry_r, RbTree::Node(rid, rp, rcol, rl, rr));
                                rewrite(ctx.model, Context::Right(node, entry_p, entry_col, entry_l, old(c.model)));
                                apply(rb_ctx_linked_node(rid, rp, rcol, rl, rr,
                                    Context::Right(node, entry_p, entry_col, entry_l, old(c.model))));
                                rewrite(rb_ctx_linked(RbTree::Node(rid, rp, rcol, rl, rr),
                                        Context::Right(node, entry_p, entry_col, entry_l, old(c.model))),
                                    ctx_node_is(Context::Right(node, entry_p, entry_col, entry_l, old(c.model)), rp));
                                reveal(ctx_node_is(Context::Right(node, entry_p, entry_col, entry_l, old(c.model)), rp));
                                rewrite(ctx_node_is(Context::Right(node, entry_p, entry_col, entry_l, old(c.model)), rp),
                                    if rp == node { 1 } else { 0 });
                                close();
                            }
                            step();
                            loop {
                                owns ctx: node_ctx_at(node);
                                owns t: rb_at(node);
                                decreases t;
                                invariant t.model != RbTree::Empty;
                                invariant rb_ctx_linked(t.model, ctx.model) == 1;
                                invariant plug(ctx.model, t.model)
                                    == plug(above, RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r));
                                invariant rb_inorder_first(t.model) == rb_inorder_first(entry_r);

                                initialize by close();
                                maintain by {
                                    match t.model {
                                        RbTree::Empty => { close(); },
                                        RbTree::Node(id, p, col, lm, rm) => {
                                            have ctx_node_is(ctx.model, p) == 1 by {
                                                apply(rb_ctx_linked_node(id, p, col, lm, rm, ctx.model));
                                                rewrite(ctx_node_is(ctx.model, p),
                                                    rb_ctx_linked(RbTree::Node(id, p, col, lm, rm), ctx.model));
                                                rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                                                close();
                                            }
                                            apply(ctx_reroot_matches_self(ctx.model, p));
                                            have plug(Context::Left(id, p, col, rm, ctx.model), lm)
                                                == plug(above, RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r)) by {
                                                reveal(plug(Context::Left(id, p, col, rm, ctx.model), lm));
                                                rewrite(plug(Context::Left(id, p, col, rm, ctx.model), lm),
                                                    plug(ctx.model, RbTree::Node(id, p, col, lm, rm)));
                                                rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                                                close();
                                            }
                                            let { left: l, right: r } = unfold(t);
                                            match lm {
                                                RbTree::Empty => {
                                                    unfold(l);
                                                    close();
                                                },
                                                RbTree::Node(lid, lp, lc, ll, lr) => {
                                                    have lp == node by {
                                                        apply(rb_parent_is_node_eq(lid, lp, lc, ll, lr, node));
                                                        close();
                                                    }
                                                    have plug(Context::Left(node, p, col, rm, ctx.model), lm)
                                                        == plug(above, RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r)) by {
                                                        rewrite(node, id);
                                                        close();
                                                    }
                                                    have rb_inorder_first(lm) == rb_inorder_first(entry_r) by {
                                                        reveal(rb_inorder_first(RbTree::Node(id, p, col, RbTree::Node(lid, lp, lc, ll, lr), rm)));
                                                        have rb_inorder_first(RbTree::Node(id, p, col, lm, rm)) == rb_inorder_first(lm) by {
                                                            rewrite(lm, RbTree::Node(lid, lp, lc, ll, lr));
                                                            close();
                                                        }
                                                        rewrite(rb_inorder_first(lm), rb_inorder_first(RbTree::Node(id, p, col, lm, rm)));
                                                        rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                                                        close();
                                                    }
                                                    have rb_ctx_linked(lm, Context::Left(node, p, col, rm, ctx.model)) == 1 by {
                                                        rewrite(lm, RbTree::Node(lid, lp, lc, ll, lr));
                                                        apply(rb_ctx_linked_node(lid, lp, lc, ll, lr, Context::Left(node, p, col, rm, ctx.model)));
                                                        rewrite(rb_ctx_linked(RbTree::Node(lid, lp, lc, ll, lr), Context::Left(node, p, col, rm, ctx.model)),
                                                            ctx_node_is(Context::Left(node, p, col, rm, ctx.model), lp));
                                                        reveal(ctx_node_is(Context::Left(node, p, col, rm, ctx.model), lp));
                                                        rewrite(ctx_node_is(Context::Left(node, p, col, rm, ctx.model), lp),
                                                            if lp == node { 1 } else { 0 });
                                                        close();
                                                    }
                                                    let frame = fold(node_ctx_at(node->rb_left), {
                                                        model: Context::Left(node, p, col, rm, ctx.model),
                                                        sibling: r, up: ctx
                                                    });
                                                    step();
                                                },
                                            }
                                        },
                                    }
                                }
                            }
                            match t.model {
                                RbTree::Empty => { close(); },
                                RbTree::Node(id, p, col, lm, rm) => {
                                    let { left: l, right: r } = unfold(t);
                                    have node == rb_inorder_first(entry_r) by {
                                        have lm == RbTree::Empty by close();
                                        reveal(rb_inorder_first(RbTree::Node(id, p, col, RbTree::Empty, rm)));
                                        have rb_inorder_first(RbTree::Node(id, p, col, lm, rm)) == id by {
                                            rewrite(lm, RbTree::Empty);
                                            close();
                                        }
                                        rewrite(node, id);
                                        rewrite(id, rb_inorder_first(RbTree::Node(id, p, col, lm, rm)));
                                        rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                                        close();
                                    }
                                    have entry_r != RbTree::Empty by close();
                                    apply(rb_inorder_first_is_head(entry_r));
                                    have rb_list_head_is(rb_inorder(entry_r), node) == 1 by {
                                        rewrite(node, rb_inorder_first(entry_r));
                                        close();
                                    }
                                    apply(rb_inorder_adjacent_right_first(above, entry_id, entry_p, entry_col, entry_l, entry_r, node));
                                    have rb_list_adjacent(rb_inorder(plug(old(c.model), old(t.model))), old(node), node) == 1 by {
                                        rewrite(old(node), entry_id);
                                        rewrite(plug(old(c.model), old(t.model)),
                                            plug(above, RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r)));
                                        close();
                                    }
                                    let sub = fold(rb_at(node), {
                                        model: RbTree::Node(id, p, col, lm, rm),
                                        left: l, right: r
                                    });
                                    have plug(ctx.model, sub.model) == plug(old(c.model), old(t.model)) by {
                                        rewrite(sub.model, RbTree::Node(id, p, col, lm, rm));
                                        rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                                        rewrite(plug(ctx.model, t.model),
                                            plug(above, RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r)));
                                        close();
                                    }
                                    have rb_ctx_linked(sub.model, ctx.model) == 1 by {
                                        rewrite(sub.model, RbTree::Node(id, p, col, lm, rm));
                                        rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                                        close();
                                    }
                                    let rest = fold(rb_remainder_at(node), { model: Remainder::More });
                                    step();
                                    close();
                                },
                            }
                        },
                    }
                },
                RbTree::Empty => {
                    unfold(er);
                    have node->rb_right == 0 by close();
                    let er = fold(rb_at(node->rb_right), { model: RbTree::Empty });
                    step();
                    step();
                    step();
                    let t = fold(rb_at(node), {
                        model: old(t.model),
                        left: el, right: er
                    });
                    have rb_inorder_last(t.model) == old(node) by {
                        rewrite(t.model, RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r));
                        rewrite(entry_r, RbTree::Empty);
                        reveal(rb_inorder_last(RbTree::Node(entry_id, entry_p, entry_col, entry_l, RbTree::Empty)));
                        rewrite(old(node), entry_id);
                        close();
                    }
                    loop {
                        owns c: node_ctx_at(node);
                        owns t: rb_at(node);
                        decreases c;
                        invariant t.model != RbTree::Empty;
                        invariant rb_ctx_linked(t.model, c.model) == 1;
                        invariant plug(c.model, t.model) == plug(old(c.model), old(t.model));
                        invariant rb_inorder_last(t.model) == old(node);

                        initialize by close();
                        maintain by {
                            match t.model {
                                RbTree::Empty => { close(); },
                                RbTree::Node(id, p, col, lm, rm) => {
                                    have ctx_node_is(c.model, p) == 1 by {
                                        apply(rb_ctx_linked_node(id, p, col, lm, rm, c.model));
                                        rewrite(ctx_node_is(c.model, p),
                                            rb_ctx_linked(RbTree::Node(id, p, col, lm, rm), c.model));
                                        rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                                        close();
                                    }
                                    let { left: l, right: r } = unfold(t);
                                    have ((node->__rb_parent_color & ~3) as (struct rb_node *)) == p by close();
                                    step();
                                    have parent == p by close();
                                    let t = fold(rb_at(node), {
                                        model: RbTree::Node(id, p, col, lm, rm),
                                        left: l, right: r
                                    });
                                    have rb_inorder_last(t.model) == old(node) by {
                                        rewrite(t.model, RbTree::Node(id, p, col, lm, rm));
                                        close();
                                    }
                                    have plug(c.model, t.model) == plug(old(c.model), old(t.model)) by {
                                        rewrite(t.model, RbTree::Node(id, p, col, lm, rm));
                                        close();
                                    }
                                    have rb_ctx_linked(t.model, c.model) == 1 by {
                                        rewrite(t.model, RbTree::Node(id, p, col, lm, rm));
                                        close();
                                    }
                                    have ctx_node_is(c.model, parent) == 1 by {
                                        rewrite(parent, p);
                                        close();
                                    }
                                    match c.model {
                                        Context::Top => {
                                            have ctx_is_right(c.model) == 0 by {
                                                rewrite(c.model, Context::Top);
                                                reveal(ctx_is_right(Context::Top));
                                                close();
                                            }
                                            have ctx_node_is(Context::Top, parent) == 1 by {
                                                rewrite(Context::Top, c.model);
                                                close();
                                            }
                                            apply(ctx_node_is_top_eq(parent));
                                            step();
                                        },
                                        Context::Left(pid, gp, pcol, sib, up) => {
                                            have ctx_node_is(Context::Left(pid, gp, pcol, sib, up), parent) == 1 by {
                                                rewrite(Context::Left(pid, gp, pcol, sib, up), c.model);
                                                close();
                                            }
                                            apply(ctx_node_is_left_eq(pid, gp, pcol, sib, up, parent));
                                            have ctx_is_right(Context::Left(pid, gp, pcol, sib, up)) == 0 by {
                                                reveal(ctx_is_right(Context::Left(pid, gp, pcol, sib, up)));
                                                close();
                                            }
                                            let { sibling: s, up: u } = unfold(c);
                                            match s.model {
                                                RbTree::Empty => {
                                                    unfold(s);
                                                    have parent->rb_right == 0 by close();
                                                    have node != parent->rb_right by close();
                                                    let s = fold(rb_at(0), { model: RbTree::Empty });
                                                    let c = fold(node_ctx_at(node), {
                                                        model: Context::Left(pid, gp, pcol, sib, up),
                                                        sibling: s, up: u
                                                    });
                                                    have ctx_is_right(c.model) == 0 by {
                                                        rewrite(c.model, Context::Left(pid, gp, pcol, sib, up));
                                                        close();
                                                    }
                                                    have ctx_node_is(c.model, parent) == 1 by {
                                                        rewrite(c.model, Context::Left(pid, gp, pcol, sib, up));
                                                        close();
                                                    }
                                                    have plug(c.model, t.model) == plug(old(c.model), old(t.model)) by {
                                                        rewrite(c.model, Context::Left(pid, gp, pcol, sib, up));
                                                        close();
                                                    }
                                                    have rb_ctx_linked(t.model, c.model) == 1 by {
                                                        rewrite(c.model, Context::Left(pid, gp, pcol, sib, up));
                                                        close();
                                                    }
                                                    step();
                                                },
                                                RbTree::Node(sid, sp, sc, sl, sr) => {
                                                    let { left: s_l, right: s_r } = unfold(s);
                                                    let { left: t_l, right: t_r } = unfold(t);
                                                    have separate(memory(node->__rb_parent_color), memory(sid->__rb_parent_color)) by close();
                                                    have node != parent->rb_right by close();
                                                    let t = fold(rb_at(node), {
                                                        model: RbTree::Node(id, p, col, lm, rm),
                                                        left: t_l, right: t_r
                                                    });
                                                    let s = fold(rb_at(sid), {
                                                        model: RbTree::Node(sid, sp, sc, sl, sr),
                                                        left: s_l, right: s_r
                                                    });
                                                    let c = fold(node_ctx_at(node), {
                                                        model: Context::Left(pid, gp, pcol, sib, up),
                                                        sibling: s, up: u
                                                    });
                                                    have ctx_is_right(c.model) == 0 by {
                                                        rewrite(c.model, Context::Left(pid, gp, pcol, sib, up));
                                                        close();
                                                    }
                                                    have ctx_node_is(c.model, parent) == 1 by {
                                                        rewrite(c.model, Context::Left(pid, gp, pcol, sib, up));
                                                        close();
                                                    }
                                                    have plug(c.model, t.model) == plug(old(c.model), old(t.model)) by {
                                                        rewrite(c.model, Context::Left(pid, gp, pcol, sib, up));
                                                        rewrite(t.model, RbTree::Node(id, p, col, lm, rm));
                                                        close();
                                                    }
                                                    have rb_ctx_linked(t.model, c.model) == 1 by {
                                                        rewrite(c.model, Context::Left(pid, gp, pcol, sib, up));
                                                        rewrite(t.model, RbTree::Node(id, p, col, lm, rm));
                                                        close();
                                                    }
                                                    have rb_inorder_last(t.model) == old(node) by {
                                                        rewrite(t.model, RbTree::Node(id, p, col, lm, rm));
                                                        close();
                                                    }
                                                    step();
                                                },
                                            }
                                        },
                                        Context::Right(pid, gp, pcol, sib, up) => {
                                            have ctx_node_is(Context::Right(pid, gp, pcol, sib, up), parent) == 1 by {
                                                rewrite(Context::Right(pid, gp, pcol, sib, up), c.model);
                                                close();
                                            }
                                            apply(ctx_node_is_right_eq(pid, gp, pcol, sib, up, parent));
                                            let { sibling: s, up: u } = unfold(c);
                                            have parent != 0 by close();
                                            have node == parent->rb_right by close();
                                            step();
                                            step();
                                            have rb_parent_is(RbTree::Node(id, p, col, lm, rm), node) == 1 by {
                                                reveal(rb_parent_is(RbTree::Node(id, p, col, lm, rm), node));
                                                rewrite(rb_parent_is(RbTree::Node(id, p, col, lm, rm), node),
                                                    if p == node { 1 } else { 0 });
                                                close();
                                            }
                                            let nt = fold(rb_at(node), {
                                                model: RbTree::Node(pid, gp, pcol, sib, RbTree::Node(id, p, col, lm, rm)),
                                                left: s, right: t
                                            });
                                            have plug(u.model, nt.model) == plug(old(c.model), old(t.model)) by {
                                                rewrite(nt.model, RbTree::Node(pid, gp, pcol, sib, RbTree::Node(id, p, col, lm, rm)));
                                                rewrite(u.model, up);
                                                reveal(plug(Context::Right(pid, gp, pcol, sib, up), RbTree::Node(id, p, col, lm, rm)));
                                                rewrite(plug(up, RbTree::Node(pid, gp, pcol, sib, RbTree::Node(id, p, col, lm, rm))),
                                                    plug(Context::Right(pid, gp, pcol, sib, up), RbTree::Node(id, p, col, lm, rm)));
                                                close();
                                            }
                                            have rb_ctx_linked(nt.model, u.model) == 1 by {
                                                rewrite(nt.model, RbTree::Node(pid, gp, pcol, sib, RbTree::Node(id, p, col, lm, rm)));
                                                rewrite(u.model, up);
                                                apply(rb_ctx_linked_node(pid, gp, pcol, sib, RbTree::Node(id, p, col, lm, rm), up));
                                                rewrite(rb_ctx_linked(RbTree::Node(pid, gp, pcol, sib, RbTree::Node(id, p, col, lm, rm)), up),
                                                    ctx_node_is(up, gp));
                                                close();
                                            }
                                            have rb_inorder_last(nt.model) == old(node) by {
                                                rewrite(nt.model, RbTree::Node(pid, gp, pcol, sib, RbTree::Node(id, p, col, lm, rm)));
                                                reveal(rb_inorder_last(RbTree::Node(pid, gp, pcol, sib, RbTree::Node(id, p, col, lm, rm))));
                                                rewrite(rb_inorder_last(RbTree::Node(pid, gp, pcol, sib, RbTree::Node(id, p, col, lm, rm))),
                                                    rb_inorder_last(RbTree::Node(id, p, col, lm, rm)));
                                                close();
                                            }
                                        },
                                    }
                                },
                            }
                        }
                    }
                    match c.model {
                        Context::Top => {
                            have ctx_node_is(Context::Top, parent) == 1 by {
                                rewrite(Context::Top, c.model);
                                close();
                            }
                            have parent == 0 by {
                                reveal(ctx_node_is(Context::Top, parent));
                                if parent == 0 {
                                    close();
                                } else {
                                    have (if parent == 0 { 1 } else { 0 }) == 0 by close();
                                    have ctx_node_is(Context::Top, parent) == 0 by {
                                        rewrite(ctx_node_is(Context::Top, parent), if parent == 0 { 1 } else { 0 });
                                        close();
                                    }
                                    close();
                                }
                            }
                            unfold(c);
                            have plug(old(c.model), old(t.model)) == t.model by {
                                rewrite(plug(old(c.model), old(t.model)), plug(c.model, t.model));
                                rewrite(c.model, Context::Top);
                                reveal(plug(Context::Top, t.model));
                                close();
                            }
                            apply(rb_inorder_last_is_end(t.model));
                            have rb_list_ends_with(rb_inorder(plug(old(c.model), old(t.model))), old(node)) == 1 by {
                                rewrite(plug(old(c.model), old(t.model)), t.model);
                                rewrite(old(node), rb_inorder_last(t.model));
                                close();
                            }
                            let rest = fold(rb_remainder_at(parent), {
                                model: Remainder::Whole(node, t.model),
                                whole: t
                            });
                            have rb_remainder_tree(rest.model) == plug(old(c.model), old(t.model)) by {
                                rewrite(rest.model, Remainder::Whole(node, t.model));
                                reveal(rb_remainder_tree(Remainder::Whole(node, t.model)));
                                rewrite(rb_remainder_tree(Remainder::Whole(node, t.model)), t.model);
                                close();
                            }
                            let ctx = fold(node_ctx_at(parent), { model: Context::Top });
                            let sub = fold(rb_at(parent), { model: RbTree::Empty });
                            step();
                            close();
                        },
                        Context::Left(pid, gp, pcol, sib, up) => {
                            have ctx_node_is(Context::Left(pid, gp, pcol, sib, up), parent) == 1 by {
                                rewrite(Context::Left(pid, gp, pcol, sib, up), c.model);
                                close();
                            }
                            have parent == pid by {
                                reveal(ctx_node_is(Context::Left(pid, gp, pcol, sib, up), parent));
                                if parent == pid {
                                    close();
                                } else {
                                    have (if parent == pid { 1 } else { 0 }) == 0 by close();
                                    have ctx_node_is(Context::Left(pid, gp, pcol, sib, up), parent) == 0 by {
                                        rewrite(ctx_node_is(Context::Left(pid, gp, pcol, sib, up), parent), if parent == pid { 1 } else { 0 });
                                        close();
                                    }
                                    close();
                                }
                            }
                            have rb_ctx_linked(t.model, Context::Left(pid, gp, pcol, sib, up)) == 1 by {
                                rewrite(Context::Left(pid, gp, pcol, sib, up), c.model);
                                close();
                            }
                            apply(rb_parent_is_from_ctx_left(t.model, pid, gp, pcol, sib, up));
                            have rb_parent_is(t.model, parent) == 1 by {
                                rewrite(parent, pid);
                                close();
                            }
                            let { sibling: s, up: ctx } = unfold(c);
                            let sub = fold(rb_at(parent), {
                                model: RbTree::Node(pid, gp, pcol, t.model, sib),
                                left: t, right: s
                            });
                            have plug(ctx.model, sub.model) == plug(old(c.model), old(t.model)) by {
                                rewrite(ctx.model, up);
                                rewrite(sub.model, RbTree::Node(pid, gp, pcol, t.model, sib));
                                reveal(plug(Context::Left(pid, gp, pcol, sib, up), t.model));
                                rewrite(plug(up, RbTree::Node(pid, gp, pcol, t.model, sib)),
                                    plug(Context::Left(pid, gp, pcol, sib, up), t.model));
                                rewrite(Context::Left(pid, gp, pcol, sib, up), c.model);
                                close();
                            }
                            have rb_ctx_linked(sub.model, ctx.model) == 1 by {
                                rewrite(ctx.model, up);
                                rewrite(sub.model, RbTree::Node(pid, gp, pcol, t.model, sib));
                                apply(rb_ctx_linked_node(pid, gp, pcol, t.model, sib, up));
                                rewrite(rb_ctx_linked(RbTree::Node(pid, gp, pcol, t.model, sib), up),
                                    ctx_node_is(up, gp));
                                close();
                            }
                            apply(rb_inorder_last_is_end(t.model));
                            have rb_list_ends_with(rb_inorder(t.model), old(node)) == 1 by {
                                rewrite(old(node), rb_inorder_last(t.model));
                                close();
                            }
                            apply(rb_inorder_adjacent_left_last(up, pid, gp, pcol, t.model, sib, old(node)));
                            have rb_list_adjacent(rb_inorder(plug(old(c.model), old(t.model))), old(node), parent) == 1 by {
                                rewrite(parent, pid);
                                rewrite(plug(old(c.model), old(t.model)),
                                    plug(up, RbTree::Node(pid, gp, pcol, t.model, sib)));
                                close();
                            }
                            let rest = fold(rb_remainder_at(parent), { model: Remainder::More });
                            step();
                            close();
                        },
                        Context::Right(pid, gp, pcol, sib, up) => {
                            have ctx_is_right(Context::Right(pid, gp, pcol, sib, up)) == 0 by {
                                rewrite(Context::Right(pid, gp, pcol, sib, up), c.model);
                                close();
                            }
                            have ctx_is_right(Context::Right(pid, gp, pcol, sib, up)) == 1 by {
                                reveal(ctx_is_right(Context::Right(pid, gp, pcol, sib, up)));
                                close();
                            }
                            have false by close();
                            close();
                        },
                    }
                },
            }
        },
    }
}

struct rb_node* rb_prev(const struct rb_node* node) {
    consumes c: node_ctx_at(node);
    consumes t: rb_at(node);
    requires t.model != RbTree::Empty;
    requires rb_ctx_linked(t.model, c.model) == 1;
    produces ctx: node_ctx_at(result);
    produces sub: rb_at(result);
    produces rest: rb_remainder_at(result);
    ensures result != 0 implies
        plug(ctx.model, sub.model) == plug(old(c.model), old(t.model));
    ensures result != 0 implies rb_ctx_linked(sub.model, ctx.model) == 1;
    ensures result != 0 implies
        rb_list_adjacent(rb_inorder(plug(old(c.model), old(t.model))), result, old(node)) == 1;
    ensures result == 0 implies
        rb_remainder_tree(rest.model) == plug(old(c.model), old(t.model));
    ensures result == 0 implies
        rb_list_head_is(rb_inorder(plug(old(c.model), old(t.model))), old(node)) == 1;
} by {
    step();
    match t.model {
        RbTree::Empty => { close(); },
        RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r) => {
            have ctx_node_is(c.model, entry_p) == 1 by {
                apply(rb_ctx_linked_node(entry_id, entry_p, entry_col, entry_l, entry_r, c.model));
                rewrite(ctx_node_is(c.model, entry_p),
                    rb_ctx_linked(RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r), c.model));
                rewrite(RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r), t.model);
                close();
            }
            apply(ctx_reroot_matches_self(c.model, entry_p));
            let { left: el, right: er } = unfold(t);
            have (node->__rb_parent_color & ~3) == address(entry_p) by deduce(
                aligned(entry_p, 8),
                node->__rb_parent_color == address(entry_p) + (node->__rb_parent_color & 1)
            );
            match c.model ensuring {
                owns c: node_ctx_at(node);
                fact c.model == old(c.model);
                fact address(entry_p) != address(node);
            } {
                Context::Top => {
                    have ctx_node_is(Context::Top, entry_p) == 1 by {
                        rewrite(Context::Top, c.model);
                        close();
                    }
                    apply(ctx_node_is_top_eq(entry_p));
                    have address(entry_p) != address(node) by close();
                },
                Context::Left(pid, gp, pcol, sib, up) => {
                    have ctx_node_is(Context::Left(pid, gp, pcol, sib, up), entry_p) == 1 by {
                        rewrite(Context::Left(pid, gp, pcol, sib, up), c.model);
                        close();
                    }
                    apply(ctx_node_is_left_eq(pid, gp, pcol, sib, up, entry_p));
                    let { sibling: cs, up: cu } = unfold(c);
                    have separate(memory(node->__rb_parent_color), memory(pid->__rb_parent_color)) by close();
                    have address(entry_p) != address(node) by close();
                    let c = fold(node_ctx_at(node), {
                        model: Context::Left(pid, gp, pcol, sib, up),
                        sibling: cs, up: cu
                    });
                    have c.model == old(c.model) by {
                        rewrite(c.model, Context::Left(pid, gp, pcol, sib, up));
                        close();
                    }
                },
                Context::Right(pid, gp, pcol, sib, up) => {
                    have ctx_node_is(Context::Right(pid, gp, pcol, sib, up), entry_p) == 1 by {
                        rewrite(Context::Right(pid, gp, pcol, sib, up), c.model);
                        close();
                    }
                    apply(ctx_node_is_right_eq(pid, gp, pcol, sib, up, entry_p));
                    let { sibling: cs, up: cu } = unfold(c);
                    have separate(memory(node->__rb_parent_color), memory(pid->__rb_parent_color)) by close();
                    have address(entry_p) != address(node) by close();
                    let c = fold(node_ctx_at(node), {
                        model: Context::Right(pid, gp, pcol, sib, up),
                        sibling: cs, up: cu
                    });
                    have c.model == old(c.model) by {
                        rewrite(c.model, Context::Right(pid, gp, pcol, sib, up));
                        close();
                    }
                },
            }
            have (address(node) & ~3) == address(node) by deduce(aligned(node, 8));
            have node->__rb_parent_color != address(node) by {
                if node->__rb_parent_color == address(node) {
                    have (address(node) & ~3) == address(entry_p) by {
                        rewrite(address(node), node->__rb_parent_color);
                        close();
                    }
                    have address(entry_p) == address(node) by {
                        rewrite(address(node), address(node) & ~3);
                        close();
                    }
                    close();
                } else {
                    close();
                }
            }
            step();
            match entry_l {
                RbTree::Node(lid, lp, lcol, ll, lr) => {
                    have lp == node by {
                        apply(rb_parent_is_node_eq(lid, lp, lcol, ll, lr, node));
                        close();
                    }
                    let { left: l_l, right: l_r } = unfold(el);
                    have node->rb_left != 0 by close();
                    let t = fold(rb_at(node->rb_left), {
                        model: entry_l,
                        left: l_l, right: l_r
                    });
                    step();
                    step();
                    let ctx = fold(node_ctx_at(node->rb_left), {
                        model: Context::Left(node, entry_p, entry_col, entry_r, old(c.model)),
                        sibling: er, up: c
                    });
                    match ctx.model {
                        Context::Top => { close(); },
                        Context::Right(f_id, f_p, f_c, f_s, above) => { close(); },
                        Context::Left(f_id, f_p, f_c, f_s, above) => {
                            have above == old(c.model) by close();
                            have plug(above, RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r))
                                == plug(old(c.model), old(t.model)) by {
                                rewrite(above, old(c.model));
                                rewrite(RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r), old(t.model));
                                close();
                            }
                            have plug(ctx.model, t.model)
                                == plug(above, RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r)) by {
                                rewrite(ctx.model, Context::Left(node, entry_p, entry_col, entry_r, old(c.model)));
                                rewrite(node, entry_id);
                                rewrite(t.model, entry_l);
                                reveal(plug(Context::Left(entry_id, entry_p, entry_col, entry_r, old(c.model)), entry_l));
                                rewrite(plug(Context::Left(entry_id, entry_p, entry_col, entry_r, old(c.model)), entry_l),
                                    plug(old(c.model), RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r)));
                                rewrite(old(c.model), above);
                                close();
                            }
                            have rb_ctx_linked(t.model, ctx.model) == 1 by {
                                rewrite(t.model, entry_l);
                                rewrite(entry_l, RbTree::Node(lid, lp, lcol, ll, lr));
                                rewrite(ctx.model, Context::Left(node, entry_p, entry_col, entry_r, old(c.model)));
                                apply(rb_ctx_linked_node(lid, lp, lcol, ll, lr,
                                    Context::Left(node, entry_p, entry_col, entry_r, old(c.model))));
                                rewrite(rb_ctx_linked(RbTree::Node(lid, lp, lcol, ll, lr),
                                        Context::Left(node, entry_p, entry_col, entry_r, old(c.model))),
                                    ctx_node_is(Context::Left(node, entry_p, entry_col, entry_r, old(c.model)), lp));
                                reveal(ctx_node_is(Context::Left(node, entry_p, entry_col, entry_r, old(c.model)), lp));
                                rewrite(ctx_node_is(Context::Left(node, entry_p, entry_col, entry_r, old(c.model)), lp),
                                    if lp == node { 1 } else { 0 });
                                close();
                            }
                            step();
                            loop {
                                owns ctx: node_ctx_at(node);
                                owns t: rb_at(node);
                                decreases t;
                                invariant t.model != RbTree::Empty;
                                invariant rb_ctx_linked(t.model, ctx.model) == 1;
                                invariant plug(ctx.model, t.model)
                                    == plug(above, RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r));
                                invariant rb_inorder_last(t.model) == rb_inorder_last(entry_l);

                                initialize by close();
                                maintain by {
                                    match t.model {
                                        RbTree::Empty => { close(); },
                                        RbTree::Node(id, p, col, lm, rm) => {
                                            have ctx_node_is(ctx.model, p) == 1 by {
                                                apply(rb_ctx_linked_node(id, p, col, lm, rm, ctx.model));
                                                rewrite(ctx_node_is(ctx.model, p),
                                                    rb_ctx_linked(RbTree::Node(id, p, col, lm, rm), ctx.model));
                                                rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                                                close();
                                            }
                                            apply(ctx_reroot_matches_self(ctx.model, p));
                                            have plug(Context::Right(id, p, col, lm, ctx.model), rm)
                                                == plug(above, RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r)) by {
                                                reveal(plug(Context::Right(id, p, col, lm, ctx.model), rm));
                                                rewrite(plug(Context::Right(id, p, col, lm, ctx.model), rm),
                                                    plug(ctx.model, RbTree::Node(id, p, col, lm, rm)));
                                                rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                                                close();
                                            }
                                            let { left: l, right: r } = unfold(t);
                                            match rm {
                                                RbTree::Empty => {
                                                    unfold(r);
                                                    close();
                                                },
                                                RbTree::Node(rid, rp, rc, rl, rr) => {
                                                    have rp == node by {
                                                        apply(rb_parent_is_node_eq(rid, rp, rc, rl, rr, node));
                                                        close();
                                                    }
                                                    have plug(Context::Right(node, p, col, lm, ctx.model), rm)
                                                        == plug(above, RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r)) by {
                                                        rewrite(node, id);
                                                        close();
                                                    }
                                                    have rb_inorder_last(rm) == rb_inorder_last(entry_l) by {
                                                        reveal(rb_inorder_last(RbTree::Node(id, p, col, lm, RbTree::Node(rid, rp, rc, rl, rr))));
                                                        have rb_inorder_last(RbTree::Node(id, p, col, lm, rm)) == rb_inorder_last(rm) by {
                                                            rewrite(rm, RbTree::Node(rid, rp, rc, rl, rr));
                                                            close();
                                                        }
                                                        rewrite(rb_inorder_last(rm), rb_inorder_last(RbTree::Node(id, p, col, lm, rm)));
                                                        rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                                                        close();
                                                    }
                                                    have rb_ctx_linked(rm, Context::Right(node, p, col, lm, ctx.model)) == 1 by {
                                                        rewrite(rm, RbTree::Node(rid, rp, rc, rl, rr));
                                                        apply(rb_ctx_linked_node(rid, rp, rc, rl, rr, Context::Right(node, p, col, lm, ctx.model)));
                                                        rewrite(rb_ctx_linked(RbTree::Node(rid, rp, rc, rl, rr), Context::Right(node, p, col, lm, ctx.model)),
                                                            ctx_node_is(Context::Right(node, p, col, lm, ctx.model), rp));
                                                        reveal(ctx_node_is(Context::Right(node, p, col, lm, ctx.model), rp));
                                                        rewrite(ctx_node_is(Context::Right(node, p, col, lm, ctx.model), rp),
                                                            if rp == node { 1 } else { 0 });
                                                        close();
                                                    }
                                                    let frame = fold(node_ctx_at(node->rb_right), {
                                                        model: Context::Right(node, p, col, lm, ctx.model),
                                                        sibling: l, up: ctx
                                                    });
                                                    step();
                                                },
                                            }
                                        },
                                    }
                                }
                            }
                            match t.model {
                                RbTree::Empty => { close(); },
                                RbTree::Node(id, p, col, lm, rm) => {
                                    let { left: l, right: r } = unfold(t);
                                    have node == rb_inorder_last(entry_l) by {
                                        have rm == RbTree::Empty by close();
                                        reveal(rb_inorder_last(RbTree::Node(id, p, col, lm, RbTree::Empty)));
                                        have rb_inorder_last(RbTree::Node(id, p, col, lm, rm)) == id by {
                                            rewrite(rm, RbTree::Empty);
                                            close();
                                        }
                                        rewrite(node, id);
                                        rewrite(id, rb_inorder_last(RbTree::Node(id, p, col, lm, rm)));
                                        rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                                        close();
                                    }
                                    have entry_l != RbTree::Empty by close();
                                    apply(rb_inorder_last_is_end(entry_l));
                                    have rb_list_ends_with(rb_inorder(entry_l), node) == 1 by {
                                        rewrite(node, rb_inorder_last(entry_l));
                                        close();
                                    }
                                    apply(rb_inorder_adjacent_left_last(above, entry_id, entry_p, entry_col, entry_l, entry_r, node));
                                    have rb_list_adjacent(rb_inorder(plug(old(c.model), old(t.model))), node, old(node)) == 1 by {
                                        rewrite(old(node), entry_id);
                                        rewrite(plug(old(c.model), old(t.model)),
                                            plug(above, RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r)));
                                        close();
                                    }
                                    let sub = fold(rb_at(node), {
                                        model: RbTree::Node(id, p, col, lm, rm),
                                        left: l, right: r
                                    });
                                    have plug(ctx.model, sub.model) == plug(old(c.model), old(t.model)) by {
                                        rewrite(sub.model, RbTree::Node(id, p, col, lm, rm));
                                        rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                                        rewrite(plug(ctx.model, t.model),
                                            plug(above, RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r)));
                                        close();
                                    }
                                    have rb_ctx_linked(sub.model, ctx.model) == 1 by {
                                        rewrite(sub.model, RbTree::Node(id, p, col, lm, rm));
                                        rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                                        close();
                                    }
                                    let rest = fold(rb_remainder_at(node), { model: Remainder::More });
                                    step();
                                    close();
                                },
                            }
                        },
                    }
                },
                RbTree::Empty => {
                    unfold(el);
                    have node->rb_left == 0 by close();
                    let el = fold(rb_at(node->rb_left), { model: RbTree::Empty });
                    step();
                    step();
                    step();
                    let t = fold(rb_at(node), {
                        model: old(t.model),
                        left: el, right: er
                    });
                    have rb_inorder_first(t.model) == old(node) by {
                        rewrite(t.model, RbTree::Node(entry_id, entry_p, entry_col, entry_l, entry_r));
                        rewrite(entry_l, RbTree::Empty);
                        reveal(rb_inorder_first(RbTree::Node(entry_id, entry_p, entry_col, RbTree::Empty, entry_r)));
                        rewrite(old(node), entry_id);
                        close();
                    }
                    loop {
                        owns c: node_ctx_at(node);
                        owns t: rb_at(node);
                        decreases c;
                        invariant t.model != RbTree::Empty;
                        invariant rb_ctx_linked(t.model, c.model) == 1;
                        invariant plug(c.model, t.model) == plug(old(c.model), old(t.model));
                        invariant rb_inorder_first(t.model) == old(node);

                        initialize by close();
                        maintain by {
                            match t.model {
                                RbTree::Empty => { close(); },
                                RbTree::Node(id, p, col, lm, rm) => {
                                    have ctx_node_is(c.model, p) == 1 by {
                                        apply(rb_ctx_linked_node(id, p, col, lm, rm, c.model));
                                        rewrite(ctx_node_is(c.model, p),
                                            rb_ctx_linked(RbTree::Node(id, p, col, lm, rm), c.model));
                                        rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                                        close();
                                    }
                                    let { left: l, right: r } = unfold(t);
                                    have ((node->__rb_parent_color & ~3) as (struct rb_node *)) == p by close();
                                    step();
                                    have parent == p by close();
                                    let t = fold(rb_at(node), {
                                        model: RbTree::Node(id, p, col, lm, rm),
                                        left: l, right: r
                                    });
                                    have rb_inorder_first(t.model) == old(node) by {
                                        rewrite(t.model, RbTree::Node(id, p, col, lm, rm));
                                        close();
                                    }
                                    have plug(c.model, t.model) == plug(old(c.model), old(t.model)) by {
                                        rewrite(t.model, RbTree::Node(id, p, col, lm, rm));
                                        close();
                                    }
                                    have rb_ctx_linked(t.model, c.model) == 1 by {
                                        rewrite(t.model, RbTree::Node(id, p, col, lm, rm));
                                        close();
                                    }
                                    have ctx_node_is(c.model, parent) == 1 by {
                                        rewrite(parent, p);
                                        close();
                                    }
                                    match c.model {
                                        Context::Top => {
                                            have ctx_is_left(c.model) == 0 by {
                                                rewrite(c.model, Context::Top);
                                                reveal(ctx_is_left(Context::Top));
                                                close();
                                            }
                                            have ctx_node_is(Context::Top, parent) == 1 by {
                                                rewrite(Context::Top, c.model);
                                                close();
                                            }
                                            apply(ctx_node_is_top_eq(parent));
                                            step();
                                        },
                                        Context::Right(pid, gp, pcol, sib, up) => {
                                            have ctx_node_is(Context::Right(pid, gp, pcol, sib, up), parent) == 1 by {
                                                rewrite(Context::Right(pid, gp, pcol, sib, up), c.model);
                                                close();
                                            }
                                            apply(ctx_node_is_right_eq(pid, gp, pcol, sib, up, parent));
                                            have ctx_is_left(Context::Right(pid, gp, pcol, sib, up)) == 0 by {
                                                reveal(ctx_is_left(Context::Right(pid, gp, pcol, sib, up)));
                                                close();
                                            }
                                            let { sibling: s, up: u } = unfold(c);
                                            match s.model {
                                                RbTree::Empty => {
                                                    unfold(s);
                                                    have parent->rb_left == 0 by close();
                                                    have node != parent->rb_left by close();
                                                    let s = fold(rb_at(0), { model: RbTree::Empty });
                                                    let c = fold(node_ctx_at(node), {
                                                        model: Context::Right(pid, gp, pcol, sib, up),
                                                        sibling: s, up: u
                                                    });
                                                    have ctx_is_left(c.model) == 0 by {
                                                        rewrite(c.model, Context::Right(pid, gp, pcol, sib, up));
                                                        close();
                                                    }
                                                    have ctx_node_is(c.model, parent) == 1 by {
                                                        rewrite(c.model, Context::Right(pid, gp, pcol, sib, up));
                                                        close();
                                                    }
                                                    have plug(c.model, t.model) == plug(old(c.model), old(t.model)) by {
                                                        rewrite(c.model, Context::Right(pid, gp, pcol, sib, up));
                                                        close();
                                                    }
                                                    have rb_ctx_linked(t.model, c.model) == 1 by {
                                                        rewrite(c.model, Context::Right(pid, gp, pcol, sib, up));
                                                        close();
                                                    }
                                                    step();
                                                },
                                                RbTree::Node(sid, sp, sc, sl, sr) => {
                                                    let { left: s_l, right: s_r } = unfold(s);
                                                    let { left: t_l, right: t_r } = unfold(t);
                                                    have separate(memory(node->__rb_parent_color), memory(sid->__rb_parent_color)) by close();
                                                    have node != parent->rb_left by close();
                                                    let t = fold(rb_at(node), {
                                                        model: RbTree::Node(id, p, col, lm, rm),
                                                        left: t_l, right: t_r
                                                    });
                                                    let s = fold(rb_at(sid), {
                                                        model: RbTree::Node(sid, sp, sc, sl, sr),
                                                        left: s_l, right: s_r
                                                    });
                                                    let c = fold(node_ctx_at(node), {
                                                        model: Context::Right(pid, gp, pcol, sib, up),
                                                        sibling: s, up: u
                                                    });
                                                    have ctx_is_left(c.model) == 0 by {
                                                        rewrite(c.model, Context::Right(pid, gp, pcol, sib, up));
                                                        close();
                                                    }
                                                    have ctx_node_is(c.model, parent) == 1 by {
                                                        rewrite(c.model, Context::Right(pid, gp, pcol, sib, up));
                                                        close();
                                                    }
                                                    have plug(c.model, t.model) == plug(old(c.model), old(t.model)) by {
                                                        rewrite(c.model, Context::Right(pid, gp, pcol, sib, up));
                                                        rewrite(t.model, RbTree::Node(id, p, col, lm, rm));
                                                        close();
                                                    }
                                                    have rb_ctx_linked(t.model, c.model) == 1 by {
                                                        rewrite(c.model, Context::Right(pid, gp, pcol, sib, up));
                                                        rewrite(t.model, RbTree::Node(id, p, col, lm, rm));
                                                        close();
                                                    }
                                                    have rb_inorder_first(t.model) == old(node) by {
                                                        rewrite(t.model, RbTree::Node(id, p, col, lm, rm));
                                                        close();
                                                    }
                                                    step();
                                                },
                                            }
                                        },
                                        Context::Left(pid, gp, pcol, sib, up) => {
                                            have ctx_node_is(Context::Left(pid, gp, pcol, sib, up), parent) == 1 by {
                                                rewrite(Context::Left(pid, gp, pcol, sib, up), c.model);
                                                close();
                                            }
                                            apply(ctx_node_is_left_eq(pid, gp, pcol, sib, up, parent));
                                            let { sibling: s, up: u } = unfold(c);
                                            have parent != 0 by close();
                                            have node == parent->rb_left by close();
                                            step();
                                            step();
                                            have rb_parent_is(RbTree::Node(id, p, col, lm, rm), node) == 1 by {
                                                reveal(rb_parent_is(RbTree::Node(id, p, col, lm, rm), node));
                                                rewrite(rb_parent_is(RbTree::Node(id, p, col, lm, rm), node),
                                                    if p == node { 1 } else { 0 });
                                                close();
                                            }
                                            let nt = fold(rb_at(node), {
                                                model: RbTree::Node(pid, gp, pcol, RbTree::Node(id, p, col, lm, rm), sib),
                                                left: t, right: s
                                            });
                                            have plug(u.model, nt.model) == plug(old(c.model), old(t.model)) by {
                                                rewrite(nt.model, RbTree::Node(pid, gp, pcol, RbTree::Node(id, p, col, lm, rm), sib));
                                                rewrite(u.model, up);
                                                reveal(plug(Context::Left(pid, gp, pcol, sib, up), RbTree::Node(id, p, col, lm, rm)));
                                                rewrite(plug(up, RbTree::Node(pid, gp, pcol, RbTree::Node(id, p, col, lm, rm), sib)),
                                                    plug(Context::Left(pid, gp, pcol, sib, up), RbTree::Node(id, p, col, lm, rm)));
                                                close();
                                            }
                                            have rb_ctx_linked(nt.model, u.model) == 1 by {
                                                rewrite(nt.model, RbTree::Node(pid, gp, pcol, RbTree::Node(id, p, col, lm, rm), sib));
                                                rewrite(u.model, up);
                                                apply(rb_ctx_linked_node(pid, gp, pcol, RbTree::Node(id, p, col, lm, rm), sib, up));
                                                rewrite(rb_ctx_linked(RbTree::Node(pid, gp, pcol, RbTree::Node(id, p, col, lm, rm), sib), up),
                                                    ctx_node_is(up, gp));
                                                close();
                                            }
                                            have rb_inorder_first(nt.model) == old(node) by {
                                                rewrite(nt.model, RbTree::Node(pid, gp, pcol, RbTree::Node(id, p, col, lm, rm), sib));
                                                reveal(rb_inorder_first(RbTree::Node(pid, gp, pcol, RbTree::Node(id, p, col, lm, rm), sib)));
                                                rewrite(rb_inorder_first(RbTree::Node(pid, gp, pcol, RbTree::Node(id, p, col, lm, rm), sib)),
                                                    rb_inorder_first(RbTree::Node(id, p, col, lm, rm)));
                                                close();
                                            }
                                        },
                                    }
                                },
                            }
                        }
                    }
                    match c.model {
                        Context::Top => {
                            have ctx_node_is(Context::Top, parent) == 1 by {
                                rewrite(Context::Top, c.model);
                                close();
                            }
                            have parent == 0 by {
                                reveal(ctx_node_is(Context::Top, parent));
                                if parent == 0 {
                                    close();
                                } else {
                                    have (if parent == 0 { 1 } else { 0 }) == 0 by close();
                                    have ctx_node_is(Context::Top, parent) == 0 by {
                                        rewrite(ctx_node_is(Context::Top, parent), if parent == 0 { 1 } else { 0 });
                                        close();
                                    }
                                    close();
                                }
                            }
                            unfold(c);
                            have plug(old(c.model), old(t.model)) == t.model by {
                                rewrite(plug(old(c.model), old(t.model)), plug(c.model, t.model));
                                rewrite(c.model, Context::Top);
                                reveal(plug(Context::Top, t.model));
                                close();
                            }
                            apply(rb_inorder_first_is_head(t.model));
                            have rb_list_head_is(rb_inorder(plug(old(c.model), old(t.model))), old(node)) == 1 by {
                                rewrite(plug(old(c.model), old(t.model)), t.model);
                                rewrite(old(node), rb_inorder_first(t.model));
                                close();
                            }
                            let rest = fold(rb_remainder_at(parent), {
                                model: Remainder::Whole(node, t.model),
                                whole: t
                            });
                            have rb_remainder_tree(rest.model) == plug(old(c.model), old(t.model)) by {
                                rewrite(rest.model, Remainder::Whole(node, t.model));
                                reveal(rb_remainder_tree(Remainder::Whole(node, t.model)));
                                rewrite(rb_remainder_tree(Remainder::Whole(node, t.model)), t.model);
                                close();
                            }
                            let ctx = fold(node_ctx_at(parent), { model: Context::Top });
                            let sub = fold(rb_at(parent), { model: RbTree::Empty });
                            step();
                            close();
                        },
                        Context::Right(pid, gp, pcol, sib, up) => {
                            have ctx_node_is(Context::Right(pid, gp, pcol, sib, up), parent) == 1 by {
                                rewrite(Context::Right(pid, gp, pcol, sib, up), c.model);
                                close();
                            }
                            have parent == pid by {
                                reveal(ctx_node_is(Context::Right(pid, gp, pcol, sib, up), parent));
                                if parent == pid {
                                    close();
                                } else {
                                    have (if parent == pid { 1 } else { 0 }) == 0 by close();
                                    have ctx_node_is(Context::Right(pid, gp, pcol, sib, up), parent) == 0 by {
                                        rewrite(ctx_node_is(Context::Right(pid, gp, pcol, sib, up), parent), if parent == pid { 1 } else { 0 });
                                        close();
                                    }
                                    close();
                                }
                            }
                            have rb_ctx_linked(t.model, Context::Right(pid, gp, pcol, sib, up)) == 1 by {
                                rewrite(Context::Right(pid, gp, pcol, sib, up), c.model);
                                close();
                            }
                            apply(rb_parent_is_from_ctx_right(t.model, pid, gp, pcol, sib, up));
                            have rb_parent_is(t.model, parent) == 1 by {
                                rewrite(parent, pid);
                                close();
                            }
                            let { sibling: s, up: ctx } = unfold(c);
                            let sub = fold(rb_at(parent), {
                                model: RbTree::Node(pid, gp, pcol, sib, t.model),
                                left: s, right: t
                            });
                            have plug(ctx.model, sub.model) == plug(old(c.model), old(t.model)) by {
                                rewrite(ctx.model, up);
                                rewrite(sub.model, RbTree::Node(pid, gp, pcol, sib, t.model));
                                reveal(plug(Context::Right(pid, gp, pcol, sib, up), t.model));
                                rewrite(plug(up, RbTree::Node(pid, gp, pcol, sib, t.model)),
                                    plug(Context::Right(pid, gp, pcol, sib, up), t.model));
                                rewrite(Context::Right(pid, gp, pcol, sib, up), c.model);
                                close();
                            }
                            have rb_ctx_linked(sub.model, ctx.model) == 1 by {
                                rewrite(ctx.model, up);
                                rewrite(sub.model, RbTree::Node(pid, gp, pcol, sib, t.model));
                                apply(rb_ctx_linked_node(pid, gp, pcol, sib, t.model, up));
                                rewrite(rb_ctx_linked(RbTree::Node(pid, gp, pcol, sib, t.model), up),
                                    ctx_node_is(up, gp));
                                close();
                            }
                            apply(rb_inorder_first_is_head(t.model));
                            have rb_list_head_is(rb_inorder(t.model), old(node)) == 1 by {
                                rewrite(old(node), rb_inorder_first(t.model));
                                close();
                            }
                            apply(rb_inorder_adjacent_right_first(up, pid, gp, pcol, sib, t.model, old(node)));
                            have rb_list_adjacent(rb_inorder(plug(old(c.model), old(t.model))), parent, old(node)) == 1 by {
                                rewrite(parent, pid);
                                rewrite(plug(old(c.model), old(t.model)),
                                    plug(up, RbTree::Node(pid, gp, pcol, sib, t.model)));
                                close();
                            }
                            let rest = fold(rb_remainder_at(parent), { model: Remainder::More });
                            step();
                            close();
                        },
                        Context::Left(pid, gp, pcol, sib, up) => {
                            have ctx_is_left(Context::Left(pid, gp, pcol, sib, up)) == 0 by {
                                rewrite(Context::Left(pid, gp, pcol, sib, up), c.model);
                                close();
                            }
                            have ctx_is_left(Context::Left(pid, gp, pcol, sib, up)) == 1 by {
                                reveal(ctx_is_left(Context::Left(pid, gp, pcol, sib, up)));
                                close();
                            }
                            have false by close();
                            close();
                        },
                    }
                },
            }
        },
    }
}
