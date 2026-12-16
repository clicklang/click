verifying "inputs/lib/rbtree.c";
import "rbtree_base.click";

function rb_postorder_first(tree: RbTree) -> struct rb_node*
    decreases tree
{
    match tree {
        RbTree::Empty => 0,
        RbTree::Node(identity, parent, color, left, right) => match left {
            RbTree::Empty => match right {
                RbTree::Empty => identity,
                RbTree::Node(rid, rp, rc, rl, rr) => rb_postorder_first(right),
            },
            RbTree::Node(lid, lp, lc, ll, lr) => rb_postorder_first(left),
        },
    }
}

theorem list_append_nonempty_right(xs: List<struct rb_node*>, ys: List<struct rb_node*>) {
    requires ys != List::Nil;
    ensures list::append(xs, ys) != List::Nil by {
        match xs {
            List::Nil => {
                rewrite(xs, List::Nil);
                reveal(list::append(List::Nil, ys));
                rewrite(list::append(List::Nil, ys), ys);
                close();
            },
            List::Cons(h, t) => {
                rewrite(xs, List::Cons(h, t));
                reveal(list::append(List::Cons(h, t), ys));
                rewrite(list::append(List::Cons(h, t), ys), List::Cons(h, list::append(t, ys)));
                close();
            },
        }
    }
}

theorem rb_postorder_nonempty(tree: RbTree) {
    requires tree != RbTree::Empty;
    ensures rb_postorder(tree) != List::Nil by {
        match tree {
            RbTree::Empty => { close(); },
            RbTree::Node(id, p, c, l, r) => {
                rewrite(tree, RbTree::Node(id, p, c, l, r));
                reveal(rb_postorder(RbTree::Node(id, p, c, l, r)));
                apply(list_append_nonempty_right(rb_postorder(r), List::Cons(id, List::Nil)));
                apply(list_append_nonempty_right(rb_postorder(l), list::append(rb_postorder(r), List::Cons(id, List::Nil))));
                rewrite(rb_postorder(RbTree::Node(id, p, c, l, r)),
                    list::append(rb_postorder(l), list::append(rb_postorder(r), List::Cons(id, List::Nil))));
                close();
            },
        }
    }
}

theorem list_head_append_left(xs: List<struct rb_node*>, ys: List<struct rb_node*>, target: struct rb_node*) {
    requires xs != List::Nil;
    requires rb_list_head_is(xs, target) == 1;
    ensures rb_list_head_is(list::append(xs, ys), target) == 1 by {
        match xs {
            List::Nil => { close(); },
            List::Cons(h, t) => {
                rewrite(xs, List::Cons(h, t));
                reveal(rb_list_head_is(List::Cons(h, t), target));
                reveal(list::append(List::Cons(h, t), ys));
                rewrite(list::append(List::Cons(h, t), ys), List::Cons(h, list::append(t, ys)));
                reveal(rb_list_head_is(List::Cons(h, list::append(t, ys)), target));
                rewrite(rb_list_head_is(List::Cons(h, list::append(t, ys)), target), if h == target { 1 } else { 0 });
                rewrite(if h == target { 1 } else { 0 }, rb_list_head_is(List::Cons(h, t), target));
                close();
            },
        }
    }
}

theorem list_ends_with_append_right(xs: List<struct rb_node*>, ys: List<struct rb_node*>, target: struct rb_node*) {
    requires ys != List::Nil;
    requires rb_list_ends_with(ys, target) == 1;
    ensures rb_list_ends_with(list::append(xs, ys), target) == 1 by {
        let ih = induct(xs);
        match xs {
            List::Nil => {
                reveal(list::append(List::Nil, ys));
                rewrite(list::append(List::Nil, ys), ys);
                close();
            },
            List::Cons(h, t) => {
                apply(ih(t, ys, target));
                apply(list_append_nonempty_right(t, ys));
                reveal(list::append(List::Cons(h, t), ys));
                rewrite(list::append(List::Cons(h, t), ys), List::Cons(h, list::append(t, ys)));
                match list::append(t, ys) {
                    List::Nil => { close(); },
                    List::Cons(nh, nt) => {
                        rewrite(list::append(t, ys), List::Cons(nh, nt));
                        reveal(rb_list_ends_with(List::Cons(h, List::Cons(nh, nt)), target));
                        rewrite(rb_list_ends_with(List::Cons(h, List::Cons(nh, nt)), target),
                            rb_list_ends_with(List::Cons(nh, nt), target));
                        rewrite(List::Cons(nh, nt), list::append(t, ys));
                        close();
                    },
                }
            },
        }
    }
}

theorem rb_postorder_ends_with_root(id: struct rb_node*, p: struct rb_node*, c: Color, l: RbTree, r: RbTree) {
    ensures rb_list_ends_with(rb_postorder(RbTree::Node(id, p, c, l, r)), id) == 1 by {
        have rb_list_ends_with(List::Cons(id, List::Nil), id) == 1 by {
            reveal(rb_list_ends_with(List::Cons(id, List::Nil), id));
            close();
        }
        apply(list_ends_with_append_right(rb_postorder(r), List::Cons(id, List::Nil), id));
        apply(list_append_nonempty_right(rb_postorder(r), List::Cons(id, List::Nil)));
        apply(list_ends_with_append_right(rb_postorder(l), list::append(rb_postorder(r), List::Cons(id, List::Nil)), id));
        reveal(rb_postorder(RbTree::Node(id, p, c, l, r)));
        rewrite(rb_postorder(RbTree::Node(id, p, c, l, r)),
            list::append(rb_postorder(l), list::append(rb_postorder(r), List::Cons(id, List::Nil))));
        close();
    }
}

theorem rb_postorder_first_is_head(tree: RbTree) {
    requires tree != RbTree::Empty;
    ensures rb_list_head_is(rb_postorder(tree), rb_postorder_first(tree)) == 1 by {
        let ih = induct(tree);
        match tree {
            RbTree::Empty => { close(); },
            RbTree::Node(id, p, c, l, r) => {
                reveal(rb_postorder(RbTree::Node(id, p, c, l, r)));
                match l {
                    RbTree::Empty => {
                        rewrite(l, RbTree::Empty);
                        reveal(rb_postorder(RbTree::Empty));
                        reveal(list::append(List::Nil, list::append(rb_postorder(r), List::Cons(id, List::Nil))));
                        match r {
                            RbTree::Empty => {
                                rewrite(r, RbTree::Empty);
                                reveal(rb_postorder_first(RbTree::Node(id, p, c, RbTree::Empty, RbTree::Empty)));
                                reveal(list::append(List::Nil, List::Cons(id, List::Nil)));
                                have rb_postorder(RbTree::Node(id, p, c, RbTree::Empty, RbTree::Empty)) == List::Cons(id, List::Nil) by {
                                    rewrite(rb_postorder(RbTree::Node(id, p, c, RbTree::Empty, RbTree::Empty)),
                                        list::append(rb_postorder(RbTree::Empty), list::append(rb_postorder(RbTree::Empty), List::Cons(id, List::Nil))));
                                    rewrite(rb_postorder(RbTree::Empty), List::Nil);
                                    rewrite(list::append(List::Nil, List::Cons(id, List::Nil)), List::Cons(id, List::Nil));
                                    close();
                                }
                                have rb_postorder_first(RbTree::Node(id, p, c, RbTree::Empty, RbTree::Empty)) == id by close();
                                rewrite(rb_postorder(RbTree::Node(id, p, c, RbTree::Empty, RbTree::Empty)), List::Cons(id, List::Nil));
                                rewrite(rb_postorder_first(RbTree::Node(id, p, c, RbTree::Empty, RbTree::Empty)), id);
                                reveal(rb_list_head_is(List::Cons(id, List::Nil), id));
                                close();
                            },
                            RbTree::Node(rid, rp, rc, rl, rr) => {
                                have r != RbTree::Empty by close();
                                apply(ih(r));
                                apply(rb_postorder_nonempty(r));
                                apply(list_head_append_left(rb_postorder(r), List::Cons(id, List::Nil), rb_postorder_first(r)));
                                reveal(rb_postorder_first(RbTree::Node(id, p, c, RbTree::Empty, RbTree::Node(rid, rp, rc, rl, rr))));
                                have rb_postorder(RbTree::Node(id, p, c, RbTree::Empty, r)) == list::append(rb_postorder(r), List::Cons(id, List::Nil)) by {
                                    rewrite(rb_postorder(RbTree::Node(id, p, c, RbTree::Empty, r)),
                                        list::append(rb_postorder(RbTree::Empty), list::append(rb_postorder(r), List::Cons(id, List::Nil))));
                                    rewrite(rb_postorder(RbTree::Empty), List::Nil);
                                    close();
                                }
                                have rb_postorder_first(RbTree::Node(id, p, c, RbTree::Empty, r)) == rb_postorder_first(r) by {
                                    rewrite(r, RbTree::Node(rid, rp, rc, rl, rr));
                                    close();
                                }
                                rewrite(rb_postorder(RbTree::Node(id, p, c, RbTree::Empty, r)), list::append(rb_postorder(r), List::Cons(id, List::Nil)));
                                rewrite(rb_postorder_first(RbTree::Node(id, p, c, RbTree::Empty, r)), rb_postorder_first(r));
                                close();
                            },
                        }
                    },
                    RbTree::Node(lid, lp, lc, ll, lr) => {
                        have l != RbTree::Empty by close();
                        apply(ih(l));
                        apply(rb_postorder_nonempty(l));
                        apply(list_head_append_left(rb_postorder(l), list::append(rb_postorder(r), List::Cons(id, List::Nil)), rb_postorder_first(l)));
                        reveal(rb_postorder_first(RbTree::Node(id, p, c, RbTree::Node(lid, lp, lc, ll, lr), r)));
                        have rb_postorder_first(RbTree::Node(id, p, c, l, r)) == rb_postorder_first(l) by {
                            rewrite(l, RbTree::Node(lid, lp, lc, ll, lr));
                            close();
                        }
                        rewrite(rb_postorder(RbTree::Node(id, p, c, l, r)),
                            list::append(rb_postorder(l), list::append(rb_postorder(r), List::Cons(id, List::Nil))));
                        rewrite(rb_postorder_first(RbTree::Node(id, p, c, l, r)), rb_postorder_first(l));
                        close();
                    },
                }
            },
        }
    }
}

theorem list_adjacent_append_left(xs: List<struct rb_node*>, ys: List<struct rb_node*>, a: struct rb_node*, b: struct rb_node*) {
    requires rb_list_adjacent(xs, a, b) == 1;
    ensures rb_list_adjacent(list::append(xs, ys), a, b) == 1 by {
        let ih = induct(xs);
        match xs {
            List::Nil => {
                reveal(rb_list_adjacent(List::Nil, a, b));
                close();
            },
            List::Cons(h, t) => {
                match t {
                    List::Nil => {
                        have rb_list_adjacent(List::Cons(h, List::Nil), a, b) == 1 by {
                            rewrite(List::Nil, t);
                            close();
                        }
                        reveal(rb_list_adjacent(List::Cons(h, List::Nil), a, b));
                        close();
                    },
                    List::Cons(next, rest) => {
                        have rb_list_adjacent(List::Cons(h, List::Cons(next, rest)), a, b) == 1 by {
                            rewrite(List::Cons(next, rest), t);
                            close();
                        }
                        rewrite(t, List::Cons(next, rest));
                        reveal(rb_list_adjacent(List::Cons(h, List::Cons(next, rest)), a, b));
                        reveal(list::append(List::Cons(h, List::Cons(next, rest)), ys));
                        reveal(list::append(List::Cons(next, rest), ys));
                        rewrite(list::append(List::Cons(h, List::Cons(next, rest)), ys),
                            List::Cons(h, list::append(List::Cons(next, rest), ys)));
                        rewrite(list::append(List::Cons(next, rest), ys),
                            List::Cons(next, list::append(rest, ys)));
                        reveal(rb_list_adjacent(List::Cons(h, List::Cons(next, list::append(rest, ys))), a, b));
                        rewrite(rb_list_adjacent(List::Cons(h, List::Cons(next, list::append(rest, ys))), a, b),
                            if h == a { if next == b { 1 } else { rb_list_adjacent(List::Cons(next, list::append(rest, ys)), a, b) } } else { rb_list_adjacent(List::Cons(next, list::append(rest, ys)), a, b) });
                        if h == a {
                            if next == b {
                                close();
                            } else {
                                have rb_list_adjacent(List::Cons(next, rest), a, b) == 1 by {
                                    have (if h == a { if next == b { 1 } else { rb_list_adjacent(List::Cons(next, rest), a, b) } } else { rb_list_adjacent(List::Cons(next, rest), a, b) }) == rb_list_adjacent(List::Cons(next, rest), a, b) by close();
                                    rewrite(rb_list_adjacent(List::Cons(next, rest), a, b),
                                        if h == a { if next == b { 1 } else { rb_list_adjacent(List::Cons(next, rest), a, b) } } else { rb_list_adjacent(List::Cons(next, rest), a, b) });
                                    rewrite(if h == a { if next == b { 1 } else { rb_list_adjacent(List::Cons(next, rest), a, b) } } else { rb_list_adjacent(List::Cons(next, rest), a, b) },
                                        rb_list_adjacent(List::Cons(h, List::Cons(next, rest)), a, b));
                                    close();
                                }
                                have rb_list_adjacent(t, a, b) == 1 by {
                                    rewrite(t, List::Cons(next, rest));
                                    close();
                                }
                                apply(ih(t, ys, a, b));
                                have rb_list_adjacent(List::Cons(next, list::append(rest, ys)), a, b) == 1 by {
                                    rewrite(List::Cons(next, list::append(rest, ys)), list::append(List::Cons(next, rest), ys));
                                    rewrite(List::Cons(next, rest), t);
                                    close();
                                }
                                close();
                            }
                        } else {
                            have rb_list_adjacent(List::Cons(next, rest), a, b) == 1 by {
                                have (if h == a { if next == b { 1 } else { rb_list_adjacent(List::Cons(next, rest), a, b) } } else { rb_list_adjacent(List::Cons(next, rest), a, b) }) == rb_list_adjacent(List::Cons(next, rest), a, b) by close();
                                rewrite(rb_list_adjacent(List::Cons(next, rest), a, b),
                                    if h == a { if next == b { 1 } else { rb_list_adjacent(List::Cons(next, rest), a, b) } } else { rb_list_adjacent(List::Cons(next, rest), a, b) });
                                rewrite(if h == a { if next == b { 1 } else { rb_list_adjacent(List::Cons(next, rest), a, b) } } else { rb_list_adjacent(List::Cons(next, rest), a, b) },
                                    rb_list_adjacent(List::Cons(h, List::Cons(next, rest)), a, b));
                                close();
                            }
                            have rb_list_adjacent(t, a, b) == 1 by {
                                rewrite(t, List::Cons(next, rest));
                                close();
                            }
                            apply(ih(t, ys, a, b));
                            have rb_list_adjacent(List::Cons(next, list::append(rest, ys)), a, b) == 1 by {
                                rewrite(List::Cons(next, list::append(rest, ys)), list::append(List::Cons(next, rest), ys));
                                rewrite(List::Cons(next, rest), t);
                                close();
                            }
                            close();
                        }
                    },
                }
            },
        }
    }
}

theorem list_adjacent_append_right(xs: List<struct rb_node*>, ys: List<struct rb_node*>, a: struct rb_node*, b: struct rb_node*) {
    requires rb_list_adjacent(ys, a, b) == 1;
    ensures rb_list_adjacent(list::append(xs, ys), a, b) == 1 by {
        let ih = induct(xs);
        match xs {
            List::Nil => {
                reveal(list::append(List::Nil, ys));
                rewrite(list::append(List::Nil, ys), ys);
                close();
            },
            List::Cons(h, t) => {
                apply(ih(t, ys, a, b));
                reveal(list::append(List::Cons(h, t), ys));
                rewrite(list::append(List::Cons(h, t), ys), List::Cons(h, list::append(t, ys)));
                match list::append(t, ys) {
                    List::Nil => {
                        have rb_list_adjacent(List::Nil, a, b) == 1 by {
                            rewrite(List::Nil, list::append(t, ys));
                            close();
                        }
                        reveal(rb_list_adjacent(List::Nil, a, b));
                        close();
                    },
                    List::Cons(next, rest) => {
                        have rb_list_adjacent(List::Cons(next, rest), a, b) == 1 by {
                            rewrite(List::Cons(next, rest), list::append(t, ys));
                            close();
                        }
                        rewrite(list::append(t, ys), List::Cons(next, rest));
                        reveal(rb_list_adjacent(List::Cons(h, List::Cons(next, rest)), a, b));
                        rewrite(rb_list_adjacent(List::Cons(h, List::Cons(next, rest)), a, b),
                            if h == a { if next == b { 1 } else { rb_list_adjacent(List::Cons(next, rest), a, b) } } else { rb_list_adjacent(List::Cons(next, rest), a, b) });
                        if h == a {
                            if next == b {
                                close();
                            } else {
                                close();
                            }
                        } else {
                            close();
                        }
                    },
                }
            },
        }
    }
}

theorem list_adjacent_boundary(xs: List<struct rb_node*>, ys: List<struct rb_node*>, a: struct rb_node*, b: struct rb_node*) {
    requires rb_list_ends_with(xs, a) == 1;
    requires rb_list_head_is(ys, b) == 1;
    ensures rb_list_adjacent(list::append(xs, ys), a, b) == 1 by {
        let ih = induct(xs);
        match ys {
            List::Nil => {
                have rb_list_head_is(List::Nil, b) == 1 by {
                    rewrite(List::Nil, ys);
                    close();
                }
                reveal(rb_list_head_is(List::Nil, b));
                close();
            },
            List::Cons(yh, yt) => {
                have rb_list_head_is(List::Cons(yh, yt), b) == 1 by {
                    rewrite(List::Cons(yh, yt), ys);
                    close();
                }
                rewrite(ys, List::Cons(yh, yt));
                reveal(rb_list_head_is(List::Cons(yh, yt), b));
                have yh == b by {
                    if yh == b { close(); } else {
                        have (if yh == b { 1 } else { 0 }) == 0 by close();
                        have rb_list_head_is(List::Cons(yh, yt), b) == 0 by {
                            rewrite(rb_list_head_is(List::Cons(yh, yt), b), if yh == b { 1 } else { 0 });
                            close();
                        }
                        close();
                    }
                }
                match xs {
                    List::Nil => {
                        reveal(rb_list_ends_with(List::Nil, a));
                        close();
                    },
                    List::Cons(xh, xt) => {
                        rewrite(xs, List::Cons(xh, xt));
                        match xt {
                            List::Nil => {
                                have rb_list_ends_with(List::Cons(xh, List::Nil), a) == 1 by {
                                    rewrite(List::Nil, xt);
                                    close();
                                }
                                rewrite(xt, List::Nil);
                                reveal(rb_list_ends_with(List::Cons(xh, List::Nil), a));
                                have xh == a by {
                                    if xh == a { close(); } else {
                                        have (if xh == a { 1 } else { 0 }) == 0 by close();
                                        have rb_list_ends_with(List::Cons(xh, List::Nil), a) == 0 by {
                                            rewrite(rb_list_ends_with(List::Cons(xh, List::Nil), a), if xh == a { 1 } else { 0 });
                                            close();
                                        }
                                        close();
                                    }
                                }
                                reveal(list::append(List::Cons(xh, List::Nil), List::Cons(yh, yt)));
                                reveal(list::append(List::Nil, List::Cons(yh, yt)));
                                rewrite(list::append(List::Cons(xh, List::Nil), List::Cons(yh, yt)),
                                    List::Cons(xh, list::append(List::Nil, List::Cons(yh, yt))));
                                rewrite(list::append(List::Nil, List::Cons(yh, yt)), List::Cons(yh, yt));
                                reveal(rb_list_adjacent(List::Cons(xh, List::Cons(yh, yt)), a, b));
                                rewrite(rb_list_adjacent(List::Cons(xh, List::Cons(yh, yt)), a, b),
                                    if xh == a { if yh == b { 1 } else { rb_list_adjacent(List::Cons(yh, yt), a, b) } } else { rb_list_adjacent(List::Cons(yh, yt), a, b) });
                                close();
                            },
                            List::Cons(xn, xr) => {
                                have rb_list_ends_with(List::Cons(xh, List::Cons(xn, xr)), a) == 1 by {
                                    rewrite(List::Cons(xn, xr), xt);
                                    close();
                                }
                                rewrite(xt, List::Cons(xn, xr));
                                reveal(rb_list_ends_with(List::Cons(xh, List::Cons(xn, xr)), a));
                                have rb_list_ends_with(List::Cons(xn, xr), a) == 1 by {
                                    rewrite(rb_list_ends_with(List::Cons(xn, xr), a), rb_list_ends_with(List::Cons(xh, List::Cons(xn, xr)), a));
                                    close();
                                }
                                have rb_list_ends_with(xt, a) == 1 by {
                                    rewrite(xt, List::Cons(xn, xr));
                                    close();
                                }
                                apply(ih(xt, List::Cons(yh, yt), a, b));
                                reveal(list::append(List::Cons(xh, List::Cons(xn, xr)), List::Cons(yh, yt)));
                                reveal(list::append(List::Cons(xn, xr), List::Cons(yh, yt)));
                                rewrite(list::append(List::Cons(xh, List::Cons(xn, xr)), List::Cons(yh, yt)),
                                    List::Cons(xh, list::append(List::Cons(xn, xr), List::Cons(yh, yt))));
                                rewrite(list::append(List::Cons(xn, xr), List::Cons(yh, yt)),
                                    List::Cons(xn, list::append(xr, List::Cons(yh, yt))));
                                reveal(rb_list_adjacent(List::Cons(xh, List::Cons(xn, list::append(xr, List::Cons(yh, yt)))), a, b));
                                rewrite(rb_list_adjacent(List::Cons(xh, List::Cons(xn, list::append(xr, List::Cons(yh, yt)))), a, b),
                                    if xh == a { if xn == b { 1 } else { rb_list_adjacent(List::Cons(xn, list::append(xr, List::Cons(yh, yt))), a, b) } } else { rb_list_adjacent(List::Cons(xn, list::append(xr, List::Cons(yh, yt))), a, b) });
                                have rb_list_adjacent(List::Cons(xn, list::append(xr, List::Cons(yh, yt))), a, b) == 1 by {
                                    rewrite(List::Cons(xn, list::append(xr, List::Cons(yh, yt))), list::append(List::Cons(xn, xr), List::Cons(yh, yt)));
                                    rewrite(List::Cons(xn, xr), xt);
                                    close();
                                }
                                if xh == a {
                                    if xn == b {
                                        close();
                                    } else {
                                        close();
                                    }
                                } else {
                                    close();
                                }
                            },
                        }
                    },
                }
            },
        }
    }
}

theorem rb_postorder_adjacent_plug(ctx: Context, sub: RbTree, a: struct rb_node*, b: struct rb_node*) {
    requires rb_list_adjacent(rb_postorder(sub), a, b) == 1;
    ensures rb_list_adjacent(rb_postorder(plug(ctx, sub)), a, b) == 1 by {
        let ih = induct(ctx);
        match ctx {
            Context::Top => {
                reveal(plug(Context::Top, sub));
                rewrite(plug(Context::Top, sub), sub);
                close();
            },
            Context::Left(id, gp, c, sib, up) => {
                have rb_list_adjacent(rb_postorder(RbTree::Node(id, gp, c, sub, sib)), a, b) == 1 by {
                    reveal(rb_postorder(RbTree::Node(id, gp, c, sub, sib)));
                    apply(list_adjacent_append_left(rb_postorder(sub), list::append(rb_postorder(sib), List::Cons(id, List::Nil)), a, b));
                    rewrite(rb_postorder(RbTree::Node(id, gp, c, sub, sib)),
                        list::append(rb_postorder(sub), list::append(rb_postorder(sib), List::Cons(id, List::Nil))));
                    close();
                }
                apply(ih(up, RbTree::Node(id, gp, c, sub, sib), a, b));
                reveal(plug(Context::Left(id, gp, c, sib, up), sub));
                rewrite(plug(Context::Left(id, gp, c, sib, up), sub), plug(up, RbTree::Node(id, gp, c, sub, sib)));
                close();
            },
            Context::Right(id, gp, c, sib, up) => {
                have rb_list_adjacent(rb_postorder(RbTree::Node(id, gp, c, sib, sub)), a, b) == 1 by {
                    reveal(rb_postorder(RbTree::Node(id, gp, c, sib, sub)));
                    apply(list_adjacent_append_left(rb_postorder(sub), List::Cons(id, List::Nil), a, b));
                    apply(list_adjacent_append_right(rb_postorder(sib), list::append(rb_postorder(sub), List::Cons(id, List::Nil)), a, b));
                    rewrite(rb_postorder(RbTree::Node(id, gp, c, sib, sub)),
                        list::append(rb_postorder(sib), list::append(rb_postorder(sub), List::Cons(id, List::Nil))));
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

theorem rb_ctx_linked_node(id: struct rb_node*, p: struct rb_node*, c: Color, l: RbTree, r: RbTree, ctx: Context) {
    ensures rb_ctx_linked(RbTree::Node(id, p, c, l, r), ctx) == ctx_node_is(ctx, p) by {
        reveal(rb_ctx_linked(RbTree::Node(id, p, c, l, r), ctx));
        close();
    }
}

theorem rb_parent_is_node_eq(id: struct rb_node*, p: struct rb_node*, c: Color, l: RbTree, r: RbTree, expected: struct rb_node*) {
    requires rb_parent_is(RbTree::Node(id, p, c, l, r), expected) == 1;
    ensures p == expected by {
        reveal(rb_parent_is(RbTree::Node(id, p, c, l, r), expected));
        if p == expected {
            close();
        } else {
            have (if p == expected { 1 } else { 0 }) == 0 by close();
            have rb_parent_is(RbTree::Node(id, p, c, l, r), expected) == 0 by {
                rewrite(rb_parent_is(RbTree::Node(id, p, c, l, r), expected), if p == expected { 1 } else { 0 });
                close();
            }
            close();
        }
    }
}

theorem ctx_node_is_top_eq(p: struct rb_node*) {
    requires ctx_node_is(Context::Top, p) == 1;
    ensures p == 0 by {
        reveal(ctx_node_is(Context::Top, p));
        if p == 0 {
            close();
        } else {
            have (if p == 0 { 1 } else { 0 }) == 0 by close();
            have ctx_node_is(Context::Top, p) == 0 by {
                rewrite(ctx_node_is(Context::Top, p), if p == 0 { 1 } else { 0 });
                close();
            }
            close();
        }
    }
}

theorem ctx_node_is_left_eq(id: struct rb_node*, gp: struct rb_node*, c: Color, sib: RbTree, up: Context, p: struct rb_node*) {
    requires ctx_node_is(Context::Left(id, gp, c, sib, up), p) == 1;
    ensures p == id by {
        reveal(ctx_node_is(Context::Left(id, gp, c, sib, up), p));
        if p == id {
            close();
        } else {
            have (if p == id { 1 } else { 0 }) == 0 by close();
            have ctx_node_is(Context::Left(id, gp, c, sib, up), p) == 0 by {
                rewrite(ctx_node_is(Context::Left(id, gp, c, sib, up), p), if p == id { 1 } else { 0 });
                close();
            }
            close();
        }
    }
}

theorem ctx_node_is_right_eq(id: struct rb_node*, gp: struct rb_node*, c: Color, sib: RbTree, up: Context, p: struct rb_node*) {
    requires ctx_node_is(Context::Right(id, gp, c, sib, up), p) == 1;
    ensures p == id by {
        reveal(ctx_node_is(Context::Right(id, gp, c, sib, up), p));
        if p == id {
            close();
        } else {
            have (if p == id { 1 } else { 0 }) == 0 by close();
            have ctx_node_is(Context::Right(id, gp, c, sib, up), p) == 0 by {
                rewrite(ctx_node_is(Context::Right(id, gp, c, sib, up), p), if p == id { 1 } else { 0 });
                close();
            }
            close();
        }
    }
}

theorem ctx_reroot_matches_self(ctx: Context, p: struct rb_node*) {
    requires ctx_node_is(ctx, p) == 1;
    ensures ctx == ctx_reroot(ctx, p) by {
        match ctx {
            Context::Top => {
                rewrite(ctx, Context::Top);
                reveal(ctx_reroot(Context::Top, p));
                close();
            },
            Context::Left(id, gp, c, sib, up) => {
                have ctx_node_is(Context::Left(id, gp, c, sib, up), p) == 1 by {
                    rewrite(Context::Left(id, gp, c, sib, up), ctx);
                    close();
                }
                apply(ctx_node_is_left_eq(id, gp, c, sib, up, p));
                rewrite(ctx, Context::Left(id, gp, c, sib, up));
                reveal(ctx_reroot(Context::Left(id, gp, c, sib, up), p));
                rewrite(ctx_reroot(Context::Left(id, gp, c, sib, up), p), Context::Left(p, gp, c, sib, up));
                rewrite(p, id);
                close();
            },
            Context::Right(id, gp, c, sib, up) => {
                have ctx_node_is(Context::Right(id, gp, c, sib, up), p) == 1 by {
                    rewrite(Context::Right(id, gp, c, sib, up), ctx);
                    close();
                }
                apply(ctx_node_is_right_eq(id, gp, c, sib, up, p));
                rewrite(ctx, Context::Right(id, gp, c, sib, up));
                reveal(ctx_reroot(Context::Right(id, gp, c, sib, up), p));
                rewrite(ctx_reroot(Context::Right(id, gp, c, sib, up), p), Context::Right(p, gp, c, sib, up));
                rewrite(p, id);
                close();
            },
        }
    }
}

struct rb_node* rb_left_deepest_node(const struct rb_node* node) {
    consumes c: node_ctx_at(node);
    consumes t: rb_at(node);
    requires t.model != RbTree::Empty;
    requires rb_ctx_linked(t.model, c.model) == 1;
    produces ctx: node_ctx_at(result);
    produces sub: rb_at(result);
    ensures result != 0;
    ensures result == rb_postorder_first(old(t.model));
    ensures plug(ctx.model, sub.model) == plug(old(c.model), old(t.model));
    ensures rb_ctx_linked(sub.model, ctx.model) == 1;
    ensures rb_left(sub.model) == RbTree::Empty;
    ensures rb_right(sub.model) == RbTree::Empty;
    ensures rb_list_head_is(rb_postorder(old(t.model)), result) == 1;
} by {
    step();
    loop {
        owns c: node_ctx_at(node);
        owns t: rb_at(node);
        decreases t;
        invariant t.model != RbTree::Empty;
        invariant rb_ctx_linked(t.model, c.model) == 1;
        invariant plug(c.model, t.model) == plug(old(c.model), old(t.model));
        invariant rb_postorder_first(t.model) == rb_postorder_first(old(t.model));

        initialize by close();
        maintain by {
            match t.model {
                RbTree::Empty => { close(); },
                RbTree::Node(id, p, col, lm, rm) => {
                    have ctx_node_is(c.model, p) == 1 by {
                        apply(rb_ctx_linked_node(id, p, col, lm, rm, c.model));
                        rewrite(ctx_node_is(c.model, p), rb_ctx_linked(RbTree::Node(id, p, col, lm, rm), c.model));
                        rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                        close();
                    }
                    apply(ctx_reroot_matches_self(c.model, p));
                    let { left: l, right: r } = unfold(t);
                    match lm {
                        RbTree::Empty => {
                            unfold(l);
                            let l = fold(rb_at(node->rb_left), { model: RbTree::Empty });
                            match rm {
                                RbTree::Empty => {
                                    unfold(r);
                                    let r = fold(rb_at(node->rb_right), { model: RbTree::Empty });
                                    let sub = fold(rb_at(node), {
                                        model: RbTree::Node(id, p, col, RbTree::Empty, RbTree::Empty),
                                        left: l, right: r
                                    });
                                    have rb_postorder_first(RbTree::Node(id, p, col, RbTree::Empty, RbTree::Empty)) == id by {
                                        reveal(rb_postorder_first(RbTree::Node(id, p, col, RbTree::Empty, RbTree::Empty)));
                                        close();
                                    }
                                    have node == rb_postorder_first(old(t.model)) by {
                                        rewrite(node, id);
                                        rewrite(id, rb_postorder_first(RbTree::Node(id, p, col, RbTree::Empty, RbTree::Empty)));
                                        close();
                                    }
                                    apply(rb_postorder_first_is_head(old(t.model)));
                                    have rb_left(sub.model) == RbTree::Empty by {
                                        rewrite(sub.model, RbTree::Node(id, p, col, RbTree::Empty, RbTree::Empty));
                                        reveal(rb_left(RbTree::Node(id, p, col, RbTree::Empty, RbTree::Empty)));
                                        close();
                                    }
                                    have rb_right(sub.model) == RbTree::Empty by {
                                        rewrite(sub.model, RbTree::Node(id, p, col, RbTree::Empty, RbTree::Empty));
                                        reveal(rb_right(RbTree::Node(id, p, col, RbTree::Empty, RbTree::Empty)));
                                        close();
                                    }
                                    match c.model {
                                        Context::Top => {
                                            unfold(c);
                                            let ctx = fold(node_ctx_at(node), { model: Context::Top });
                                            step_until(function.exit);
                                            close();
                                        },
                                        Context::Left(cid, cgp, ccol, csib, cup) => {
                                            let { sibling: cs, up: cu } = unfold(c);
                                            let ctx = fold(node_ctx_at(node), {
                                                model: Context::Left(cid, cgp, ccol, csib, cup),
                                                sibling: cs, up: cu
                                            });
                                            step_until(function.exit);
                                            close();
                                        },
                                        Context::Right(cid, cgp, ccol, csib, cup) => {
                                            let { sibling: cs, up: cu } = unfold(c);
                                            let ctx = fold(node_ctx_at(node), {
                                                model: Context::Right(cid, cgp, ccol, csib, cup),
                                                sibling: cs, up: cu
                                            });
                                            step_until(function.exit);
                                            close();
                                        },
                                    }
                                },
                                RbTree::Node(rid, rp, rc, rl, rr) => {
                                    finish();
                                    let { left: rl_res, right: rr_res } = unfold(r);
                                    have node->rb_right != 0 by close();
                                    let r = fold(rb_at(node->rb_right), {
                                        model: RbTree::Node(rid, rp, rc, rl, rr),
                                        left: rl_res, right: rr_res
                                    });
                                    have plug(Context::Right(id, p, col, RbTree::Empty, c.model), rm) == plug(old(c.model), old(t.model)) by {
                                        reveal(plug(Context::Right(id, p, col, RbTree::Empty, c.model), rm));
                                        rewrite(plug(Context::Right(id, p, col, RbTree::Empty, c.model), rm),
                                            plug(c.model, RbTree::Node(id, p, col, RbTree::Empty, rm)));
                                        close();
                                    }
                                    have rb_postorder_first(rm) == rb_postorder_first(old(t.model)) by {
                                        reveal(rb_postorder_first(RbTree::Node(id, p, col, RbTree::Empty, RbTree::Node(rid, rp, rc, rl, rr))));
                                        close();
                                    }
                                    have rb_ctx_linked(rm, Context::Right(id, p, col, RbTree::Empty, c.model)) == 1 by {
                                        apply(rb_parent_is_node_eq(rid, rp, rc, rl, rr, node));
                                        apply(rb_ctx_linked_node(rid, rp, rc, rl, rr, Context::Right(id, p, col, RbTree::Empty, c.model)));
                                        reveal(ctx_node_is(Context::Right(id, p, col, RbTree::Empty, c.model), rp));
                                        rewrite(rm, RbTree::Node(rid, rp, rc, rl, rr));
                                        rewrite(rb_ctx_linked(RbTree::Node(rid, rp, rc, rl, rr), Context::Right(id, p, col, RbTree::Empty, c.model)),
                                            ctx_node_is(Context::Right(id, p, col, RbTree::Empty, c.model), rp));
                                        rewrite(ctx_node_is(Context::Right(id, p, col, RbTree::Empty, c.model), rp), if rp == id { 1 } else { 0 });
                                        rewrite(rp, id);
                                        close();
                                    }
                                    let frame = fold(node_ctx_at(node->rb_right), {
                                        model: Context::Right(id, p, col, RbTree::Empty, c.model),
                                        sibling: l, up: c
                                    });
                                    step();
                                    step();
                                    step();
                                },
                            }
                        },
                        RbTree::Node(lid, lp, lc, ll, lr) => {
                            finish();
                            let { left: ll_res, right: lr_res } = unfold(l);
                            have node->rb_left != 0 by close();
                            let l = fold(rb_at(node->rb_left), {
                                model: RbTree::Node(lid, lp, lc, ll, lr),
                                left: ll_res, right: lr_res
                            });
                            have plug(Context::Left(id, p, col, rm, c.model), lm) == plug(old(c.model), old(t.model)) by {
                                reveal(plug(Context::Left(id, p, col, rm, c.model), lm));
                                rewrite(plug(Context::Left(id, p, col, rm, c.model), lm),
                                    plug(c.model, RbTree::Node(id, p, col, lm, rm)));
                                close();
                            }
                            have rb_postorder_first(lm) == rb_postorder_first(old(t.model)) by {
                                reveal(rb_postorder_first(RbTree::Node(id, p, col, RbTree::Node(lid, lp, lc, ll, lr), rm)));
                                close();
                            }
                            have rb_ctx_linked(lm, Context::Left(id, p, col, rm, c.model)) == 1 by {
                                apply(rb_parent_is_node_eq(lid, lp, lc, ll, lr, node));
                                apply(rb_ctx_linked_node(lid, lp, lc, ll, lr, Context::Left(id, p, col, rm, c.model)));
                                reveal(ctx_node_is(Context::Left(id, p, col, rm, c.model), lp));
                                rewrite(lm, RbTree::Node(lid, lp, lc, ll, lr));
                                rewrite(rb_ctx_linked(RbTree::Node(lid, lp, lc, ll, lr), Context::Left(id, p, col, rm, c.model)),
                                    ctx_node_is(Context::Left(id, p, col, rm, c.model), lp));
                                rewrite(ctx_node_is(Context::Left(id, p, col, rm, c.model), lp), if lp == id { 1 } else { 0 });
                                rewrite(lp, id);
                                close();
                            }
                            let frame = fold(node_ctx_at(node->rb_left), {
                                model: Context::Left(id, p, col, rm, c.model),
                                sibling: r, up: c
                            });
                            step();
                            step();
                        },
                    }
                },
            }
        }
    }
    close();
}

struct rb_node* rb_first_postorder(const struct rb_root* root) {
    views root->rb_node;
    consumes t: rb_at(root->rb_node);
    requires root != 0;
    requires rb_parent_is(t.model, 0) == 1;
    produces ctx: node_ctx_at(result);
    produces sub: rb_at(result);
    ensures plug(ctx.model, sub.model) == old(t.model);
    ensures rb_ctx_linked(sub.model, ctx.model) == 1;
    ensures rb_left(sub.model) == RbTree::Empty;
    ensures rb_right(sub.model) == RbTree::Empty;
    ensures old(t.model) == RbTree::Empty implies result == 0;
    ensures old(t.model) != RbTree::Empty implies result != 0;
    ensures old(t.model) != RbTree::Empty implies
        rb_list_head_is(rb_postorder(old(t.model)), result) == 1;
} by {
    match t.model {
        RbTree::Empty => {
            unfold(t);
            let sub = fold(rb_at(0), { model: RbTree::Empty });
            let ctx = fold(node_ctx_at(0), { model: Context::Top });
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
            have rb_left(sub.model) == RbTree::Empty by {
                rewrite(sub.model, RbTree::Empty);
                reveal(rb_left(RbTree::Empty));
                close();
            }
            have rb_right(sub.model) == RbTree::Empty by {
                rewrite(sub.model, RbTree::Empty);
                reveal(rb_right(RbTree::Empty));
                close();
            }
            step_until(function.exit);
            close();
        },
        RbTree::Node(id, p, col, lm, rm) => {
            let { left: l, right: r } = unfold(t);
            have root->rb_node != 0 by close();
            have p == 0 by {
                apply(rb_parent_is_node_eq(id, p, col, lm, rm, 0));
                close();
            }
            let t_re = fold(rb_at(root->rb_node), {
                model: RbTree::Node(id, p, col, lm, rm),
                left: l, right: r
            });
            let c = fold(node_ctx_at(root->rb_node), { model: Context::Top });
            have rb_ctx_linked(t_re.model, c.model) == 1 by {
                rewrite(t_re.model, RbTree::Node(id, p, col, lm, rm));
                rewrite(c.model, Context::Top);
                apply(rb_ctx_linked_node(id, p, col, lm, rm, Context::Top));
                reveal(ctx_node_is(Context::Top, p));
                close();
            }
            step();
            step();
            let { ctx: ctx, sub: sub } = step(rb_left_deepest_node, { c: c, t: t_re });
            have plug(Context::Top, old(t.model)) == old(t.model) by {
                reveal(plug(Context::Top, old(t.model)));
                close();
            }
            step_until(function.exit);
            close();
        },
    }
}

struct rb_node* rb_next_postorder(const struct rb_node* node) {
    consumes c: node_ctx_at(node);
    consumes t: rb_at(node);
    requires t.model == RbTree::Empty implies c.model == Context::Top;
    requires rb_ctx_linked(t.model, c.model) == 1;
    produces ctx: node_ctx_at(result);
    produces sub: rb_at(result);
    produces rest: rb_remainder_at(result);
    ensures old(t.model) == RbTree::Empty implies result == 0;
    ensures result != 0 implies
        plug(ctx.model, sub.model) == plug(old(c.model), old(t.model));
    ensures result != 0 implies rb_ctx_linked(sub.model, ctx.model) == 1;
    ensures result != 0 implies
        rb_list_adjacent(rb_postorder(plug(old(c.model), old(t.model))), node, result) == 1;
    ensures result == 0 implies
        rb_remainder_tree(rest.model) == plug(old(c.model), old(t.model));
    ensures old(t.model) != RbTree::Empty and result == 0 implies
        rb_list_ends_with(rb_postorder(plug(old(c.model), old(t.model))), node) == 1;
} by {
    match t.model {
        RbTree::Empty => {
            unfold(t);
            have c.model == Context::Top by close();
            unfold(c);
            let ctx = fold(node_ctx_at(0), { model: Context::Top });
            let sub = fold(rb_at(0), { model: RbTree::Empty });
            let whole = fold(rb_at(0), { model: RbTree::Empty });
            let rest = fold(rb_remainder_at(0), {
                model: Remainder::Whole(0, RbTree::Empty),
                whole: whole
            });
            have plug(old(c.model), old(t.model)) == RbTree::Empty by {
                rewrite(old(c.model), Context::Top);
                rewrite(old(t.model), RbTree::Empty);
                reveal(plug(Context::Top, RbTree::Empty));
                close();
            }
            have rb_remainder_tree(rest.model) == RbTree::Empty by {
                rewrite(rest.model, Remainder::Whole(0, RbTree::Empty));
                reveal(rb_remainder_tree(Remainder::Whole(0, RbTree::Empty)));
                close();
            }
            step_until(function.exit);
            close();
        },
        RbTree::Node(id, p, col, lm, rm) => {
            have ctx_node_is(old(c.model), p) == 1 by {
                apply(rb_ctx_linked_node(id, p, col, lm, rm, old(c.model)));
                rewrite(ctx_node_is(old(c.model), p), rb_ctx_linked(RbTree::Node(id, p, col, lm, rm), old(c.model)));
                rewrite(RbTree::Node(id, p, col, lm, rm), t.model);
                close();
            }
            match c.model {
                Context::Top => {
                    have p == 0 by {
                        apply(ctx_node_is_top_eq(p));
                        close();
                    }
                    let { left: l, right: r } = unfold(t);
                    unfold(c);
                    step();
                    step();
                    step();
                    step();
                    have parent == 0 by close();
                    let whole = fold(rb_at(node), {
                        model: RbTree::Node(id, p, col, lm, rm),
                        left: l, right: r
                    });
                    let ctx = fold(node_ctx_at(0), { model: Context::Top });
                    let sub = fold(rb_at(0), { model: RbTree::Empty });
                    let rest = fold(rb_remainder_at(0), {
                        model: Remainder::Whole(node, RbTree::Node(id, p, col, lm, rm)),
                        whole: whole
                    });
                    have plug(old(c.model), old(t.model)) == RbTree::Node(id, p, col, lm, rm) by {
                        rewrite(old(c.model), Context::Top);
                        reveal(plug(Context::Top, old(t.model)));
                        close();
                    }
                    have rb_remainder_tree(rest.model) == RbTree::Node(id, p, col, lm, rm) by {
                        rewrite(rest.model, Remainder::Whole(node, RbTree::Node(id, p, col, lm, rm)));
                        reveal(rb_remainder_tree(Remainder::Whole(node, RbTree::Node(id, p, col, lm, rm))));
                        close();
                    }
                    apply(rb_postorder_ends_with_root(id, p, col, lm, rm));
                    step_until(function.exit);
                    close();
                },
                Context::Left(pid, gp, pcol, sib_m, up_m) => {
                    have p == pid by {
                        apply(ctx_node_is_left_eq(pid, gp, pcol, sib_m, up_m, p));
                        close();
                    }
                    let { left: l, right: r } = unfold(t);
                    let { sibling: sib, up: ctx } = unfold(c);
                    step();
                    step();
                    step();
                    step();
                    have parent == pid by close();
                    have parent != 0 by close();
                    have node == parent->rb_left by close();
                    let t_re = fold(rb_at(node), {
                        model: RbTree::Node(id, p, col, lm, rm),
                        left: l, right: r
                    });
                    match sib_m {
                        RbTree::Empty => {
                            unfold(sib);
                            have parent->rb_right == 0 by close();
                            let sib_re = fold(rb_at(parent->rb_right), { model: RbTree::Empty });
                            have rb_parent_is(RbTree::Node(id, p, col, lm, rm), pid) == 1 by {
                                reveal(rb_parent_is(RbTree::Node(id, p, col, lm, rm), pid));
                                close();
                            }
                            let sub = fold(rb_at(pid), {
                                model: RbTree::Node(pid, gp, pcol, RbTree::Node(id, p, col, lm, rm), RbTree::Empty),
                                left: t_re, right: sib_re
                            });
                            let rest = fold(rb_remainder_at(pid), { model: Remainder::More });
                            have plug(ctx.model, sub.model) == plug(old(c.model), old(t.model)) by {
                                rewrite(old(c.model), Context::Left(pid, gp, pcol, RbTree::Empty, up_m));
                                reveal(plug(Context::Left(pid, gp, pcol, RbTree::Empty, up_m), old(t.model)));
                                close();
                            }
                            have rb_ctx_linked(sub.model, ctx.model) == 1 by {
                                apply(rb_ctx_linked_node(pid, gp, pcol, RbTree::Node(id, p, col, lm, rm), RbTree::Empty, up_m));
                                close();
                            }
                            have rb_list_adjacent(rb_postorder(RbTree::Node(pid, gp, pcol, RbTree::Node(id, p, col, lm, rm), RbTree::Empty)), node, pid) == 1 by {
                                apply(rb_postorder_ends_with_root(id, p, col, lm, rm));
                                have rb_list_head_is(List::Cons(pid, List::Nil), pid) == 1 by {
                                    reveal(rb_list_head_is(List::Cons(pid, List::Nil), pid));
                                    close();
                                }
                                apply(list_adjacent_boundary(rb_postorder(RbTree::Node(id, p, col, lm, rm)), List::Cons(pid, List::Nil), id, pid));
                                reveal(rb_postorder(RbTree::Node(pid, gp, pcol, RbTree::Node(id, p, col, lm, rm), RbTree::Empty)));
                                reveal(rb_postorder(RbTree::Empty));
                                reveal(list::append(List::Nil, List::Cons(pid, List::Nil)));
                                rewrite(rb_postorder(RbTree::Node(pid, gp, pcol, RbTree::Node(id, p, col, lm, rm), RbTree::Empty)),
                                    list::append(rb_postorder(RbTree::Node(id, p, col, lm, rm)), list::append(rb_postorder(RbTree::Empty), List::Cons(pid, List::Nil))));
                                rewrite(rb_postorder(RbTree::Empty), List::Nil);
                                rewrite(list::append(List::Nil, List::Cons(pid, List::Nil)), List::Cons(pid, List::Nil));
                                rewrite(node, id);
                                close();
                            }
                            apply(rb_postorder_adjacent_plug(up_m, RbTree::Node(pid, gp, pcol, RbTree::Node(id, p, col, lm, rm), RbTree::Empty), node, pid));
                            step_until(function.exit);
                            close();
                        },
                        RbTree::Node(sid, sp, scol, sl, sr) => {
                            let { left: sl_res, right: sr_res } = unfold(sib);
                            have parent->rb_right != 0 by close();
                            let sib_re = fold(rb_at(parent->rb_right), {
                                model: RbTree::Node(sid, sp, scol, sl, sr),
                                left: sl_res, right: sr_res
                            });
                            have rb_parent_is(RbTree::Node(id, p, col, lm, rm), pid) == 1 by {
                                reveal(rb_parent_is(RbTree::Node(id, p, col, lm, rm), pid));
                                close();
                            }
                            let c_next = fold(node_ctx_at(parent->rb_right), {
                                model: Context::Right(pid, gp, pcol, RbTree::Node(id, p, col, lm, rm), up_m),
                                sibling: t_re, up: ctx
                            });
                            have rb_ctx_linked(sib_re.model, c_next.model) == 1 by {
                                apply(rb_parent_is_node_eq(sid, sp, scol, sl, sr, pid));
                                apply(rb_ctx_linked_node(sid, sp, scol, sl, sr, c_next.model));
                                reveal(ctx_node_is(Context::Right(pid, gp, pcol, RbTree::Node(id, p, col, lm, rm), up_m), sp));
                                rewrite(sib_re.model, RbTree::Node(sid, sp, scol, sl, sr));
                                rewrite(rb_ctx_linked(RbTree::Node(sid, sp, scol, sl, sr), c_next.model), ctx_node_is(c_next.model, sp));
                                rewrite(c_next.model, Context::Right(pid, gp, pcol, RbTree::Node(id, p, col, lm, rm), up_m));
                                rewrite(ctx_node_is(Context::Right(pid, gp, pcol, RbTree::Node(id, p, col, lm, rm), up_m), sp), if sp == pid { 1 } else { 0 });
                                close();
                            }
                            have plug(c_next.model, sib_re.model) == plug(old(c.model), old(t.model)) by {
                                rewrite(old(c.model), Context::Left(pid, gp, pcol, sib_m, up_m));
                                reveal(plug(Context::Left(pid, gp, pcol, sib_m, up_m), old(t.model)));
                                reveal(plug(Context::Right(pid, gp, pcol, RbTree::Node(id, p, col, lm, rm), up_m), sib_m));
                                close();
                            }
                            step();
                            let { result: deepest, ctx: ctx, sub: sub } = step(rb_left_deepest_node, { c: c_next, t: sib_re });
                            let rest = fold(rb_remainder_at(deepest), { model: Remainder::More });
                            have rb_list_adjacent(rb_postorder(RbTree::Node(pid, gp, pcol, RbTree::Node(id, p, col, lm, rm), sib_m)), node, deepest) == 1 by {
                                apply(rb_postorder_ends_with_root(id, p, col, lm, rm));
                                apply(rb_postorder_nonempty(sib_m));
                                apply(list_head_append_left(rb_postorder(sib_m), List::Cons(pid, List::Nil), deepest));
                                apply(list_adjacent_boundary(rb_postorder(RbTree::Node(id, p, col, lm, rm)),
                                    list::append(rb_postorder(sib_m), List::Cons(pid, List::Nil)), id, deepest));
                                reveal(rb_postorder(RbTree::Node(pid, gp, pcol, RbTree::Node(id, p, col, lm, rm), sib_m)));
                                rewrite(rb_postorder(RbTree::Node(pid, gp, pcol, RbTree::Node(id, p, col, lm, rm), sib_m)),
                                    list::append(rb_postorder(RbTree::Node(id, p, col, lm, rm)),
                                        list::append(rb_postorder(sib_m), List::Cons(pid, List::Nil))));
                                rewrite(node, id);
                                close();
                            }
                            apply(rb_postorder_adjacent_plug(up_m, RbTree::Node(pid, gp, pcol, RbTree::Node(id, p, col, lm, rm), sib_m), node, deepest));
                            step_until(function.exit);
                            close();
                        },
                    }
                },
                Context::Right(pid, gp, pcol, sib_m, up_m) => {
                    have p == pid by {
                        apply(ctx_node_is_right_eq(pid, gp, pcol, sib_m, up_m, p));
                        close();
                    }
                    let { left: l, right: r } = unfold(t);
                    let { sibling: sib, up: ctx } = unfold(c);
                    match sib_m {
                        RbTree::Empty => {
                            unfold(sib);
                            have node != pid->rb_left by close();
                            let sib_re = fold(rb_at(pid->rb_left), { model: RbTree::Empty });
                            let t_re = fold(rb_at(node), {
                                model: RbTree::Node(id, p, col, lm, rm),
                                left: l, right: r
                            });
                            step();
                            step();
                            step();
                            step();
                            have parent == pid by close();
                            have rb_parent_is(RbTree::Node(id, p, col, lm, rm), pid) == 1 by {
                                reveal(rb_parent_is(RbTree::Node(id, p, col, lm, rm), pid));
                                close();
                            }
                            let sub = fold(rb_at(pid), {
                                model: RbTree::Node(pid, gp, pcol, RbTree::Empty, RbTree::Node(id, p, col, lm, rm)),
                                left: sib_re, right: t_re
                            });
                            let rest = fold(rb_remainder_at(pid), { model: Remainder::More });
                            have plug(ctx.model, sub.model) == plug(old(c.model), old(t.model)) by {
                                rewrite(old(c.model), Context::Right(pid, gp, pcol, RbTree::Empty, up_m));
                                reveal(plug(Context::Right(pid, gp, pcol, RbTree::Empty, up_m), old(t.model)));
                                close();
                            }
                            have rb_ctx_linked(sub.model, ctx.model) == 1 by {
                                apply(rb_ctx_linked_node(pid, gp, pcol, RbTree::Empty, RbTree::Node(id, p, col, lm, rm), up_m));
                                close();
                            }
                            have rb_list_adjacent(rb_postorder(RbTree::Node(pid, gp, pcol, RbTree::Empty, RbTree::Node(id, p, col, lm, rm))), node, pid) == 1 by {
                                apply(rb_postorder_ends_with_root(id, p, col, lm, rm));
                                have rb_list_head_is(List::Cons(pid, List::Nil), pid) == 1 by {
                                    reveal(rb_list_head_is(List::Cons(pid, List::Nil), pid));
                                    close();
                                }
                                apply(list_adjacent_boundary(rb_postorder(RbTree::Node(id, p, col, lm, rm)), List::Cons(pid, List::Nil), id, pid));
                                apply(list_adjacent_append_right(rb_postorder(RbTree::Empty),
                                    list::append(rb_postorder(RbTree::Node(id, p, col, lm, rm)), List::Cons(pid, List::Nil)), id, pid));
                                reveal(rb_postorder(RbTree::Node(pid, gp, pcol, RbTree::Empty, RbTree::Node(id, p, col, lm, rm))));
                                rewrite(rb_postorder(RbTree::Node(pid, gp, pcol, RbTree::Empty, RbTree::Node(id, p, col, lm, rm))),
                                    list::append(rb_postorder(RbTree::Empty),
                                        list::append(rb_postorder(RbTree::Node(id, p, col, lm, rm)), List::Cons(pid, List::Nil))));
                                rewrite(node, id);
                                close();
                            }
                            apply(rb_postorder_adjacent_plug(up_m, RbTree::Node(pid, gp, pcol, RbTree::Empty, RbTree::Node(id, p, col, lm, rm)), node, pid));
                            step_until(function.exit);
                            close();
                        },
                        RbTree::Node(sid, sp, scol, sl, sr) => {
                            let { left: sl_res, right: sr_res } = unfold(sib);
                            have separate(memory(node->__rb_parent_color), memory(pid->rb_left->__rb_parent_color)) by close();
                            have node != pid->rb_left by close();
                            let sib_re = fold(rb_at(pid->rb_left), {
                                model: RbTree::Node(sid, sp, scol, sl, sr),
                                left: sl_res, right: sr_res
                            });
                            let t_re = fold(rb_at(node), {
                                model: RbTree::Node(id, p, col, lm, rm),
                                left: l, right: r
                            });
                            step();
                            step();
                            step();
                            step();
                            have parent == pid by close();
                            have rb_parent_is(RbTree::Node(id, p, col, lm, rm), pid) == 1 by {
                                reveal(rb_parent_is(RbTree::Node(id, p, col, lm, rm), pid));
                                close();
                            }
                            let sub = fold(rb_at(pid), {
                                model: RbTree::Node(pid, gp, pcol, sib_m, RbTree::Node(id, p, col, lm, rm)),
                                left: sib_re, right: t_re
                            });
                            let rest = fold(rb_remainder_at(pid), { model: Remainder::More });
                            have plug(ctx.model, sub.model) == plug(old(c.model), old(t.model)) by {
                                rewrite(old(c.model), Context::Right(pid, gp, pcol, sib_m, up_m));
                                reveal(plug(Context::Right(pid, gp, pcol, sib_m, up_m), old(t.model)));
                                close();
                            }
                            have rb_ctx_linked(sub.model, ctx.model) == 1 by {
                                apply(rb_ctx_linked_node(pid, gp, pcol, sib_m, RbTree::Node(id, p, col, lm, rm), up_m));
                                close();
                            }
                            have rb_list_adjacent(rb_postorder(RbTree::Node(pid, gp, pcol, sib_m, RbTree::Node(id, p, col, lm, rm))), node, pid) == 1 by {
                                apply(rb_postorder_ends_with_root(id, p, col, lm, rm));
                                have rb_list_head_is(List::Cons(pid, List::Nil), pid) == 1 by {
                                    reveal(rb_list_head_is(List::Cons(pid, List::Nil), pid));
                                    close();
                                }
                                apply(list_adjacent_boundary(rb_postorder(RbTree::Node(id, p, col, lm, rm)), List::Cons(pid, List::Nil), id, pid));
                                apply(list_adjacent_append_right(rb_postorder(sib_m),
                                    list::append(rb_postorder(RbTree::Node(id, p, col, lm, rm)), List::Cons(pid, List::Nil)), id, pid));
                                reveal(rb_postorder(RbTree::Node(pid, gp, pcol, sib_m, RbTree::Node(id, p, col, lm, rm))));
                                rewrite(rb_postorder(RbTree::Node(pid, gp, pcol, sib_m, RbTree::Node(id, p, col, lm, rm))),
                                    list::append(rb_postorder(sib_m),
                                        list::append(rb_postorder(RbTree::Node(id, p, col, lm, rm)), List::Cons(pid, List::Nil))));
                                rewrite(node, id);
                                close();
                            }
                            apply(rb_postorder_adjacent_plug(up_m, RbTree::Node(pid, gp, pcol, sib_m, RbTree::Node(id, p, col, lm, rm)), node, pid));
                            step_until(function.exit);
                            close();
                        },
                    }
                },
            }
        },
    }
}
