import click::separation;

verifying "inputs/lib/rbtree.c";
import "rbtree_helpers.click";

resource copied_node(n: struct rb_node*, parent: struct rb_node*, left_ptr: struct rb_node*, right_ptr: struct rb_node*) {
    field color: Color;
    owns n->__rb_parent_color;
    owns n->rb_left;
    owns n->rb_right;
    fact n != 0;
    fact aligned(n, 8);
    fact aligned(parent, 8);
    fact n->__rb_parent_color == address(parent) + (n->__rb_parent_color & 1);
    fact ((n->__rb_parent_color & ~3) as (struct rb_node *)) == parent;
    fact (n->__rb_parent_color & 1) == color_bit(color);
    fact n->rb_left == left_ptr;
    fact n->rb_right == right_ptr;
}

theorem rb_reparent_preserves_parent_is(tree: RbTree, new_parent: struct rb_node*) {
    ensures rb_parent_is(rb_reparent(tree, new_parent), new_parent) == 1 by {
        match tree {
            RbTree::Empty => {
                rewrite(tree, RbTree::Empty);
                reveal(rb_reparent(RbTree::Empty, new_parent));
                rewrite(rb_reparent(RbTree::Empty, new_parent), RbTree::Empty);
                reveal(rb_parent_is(RbTree::Empty, new_parent));
                close();
            },
            RbTree::Node(id, p, col, l, r) => {
                rewrite(tree, RbTree::Node(id, p, col, l, r));
                reveal(rb_reparent(RbTree::Node(id, p, col, l, r), new_parent));
                rewrite(rb_reparent(RbTree::Node(id, p, col, l, r), new_parent),
                    RbTree::Node(id, new_parent, col, l, r));
                reveal(rb_parent_is(RbTree::Node(id, new_parent, col, l, r), new_parent));
                close();
            },
        }
    }
}

theorem rb_reparent_preserves_inorder(tree: RbTree, new_parent: struct rb_node*) {
    ensures rb_inorder(rb_reparent(tree, new_parent)) == rb_inorder(tree) by {
        match tree {
            RbTree::Empty => {
                rewrite(tree, RbTree::Empty);
                reveal(rb_reparent(RbTree::Empty, new_parent));
                rewrite(rb_reparent(RbTree::Empty, new_parent), RbTree::Empty);
                close();
            },
            RbTree::Node(id, p, col, l, r) => {
                rewrite(tree, RbTree::Node(id, p, col, l, r));
                reveal(rb_reparent(RbTree::Node(id, p, col, l, r), new_parent));
                rewrite(rb_reparent(RbTree::Node(id, p, col, l, r), new_parent),
                    RbTree::Node(id, new_parent, col, l, r));
                reveal(rb_inorder(RbTree::Node(id, new_parent, col, l, r)));
                reveal(rb_inorder(RbTree::Node(id, p, col, l, r)));
                rewrite(rb_inorder(RbTree::Node(id, new_parent, col, l, r)),
                    list::append(rb_inorder(l), List::Cons(id, rb_inorder(r))));
                rewrite(rb_inorder(RbTree::Node(id, p, col, l, r)),
                    list::append(rb_inorder(l), List::Cons(id, rb_inorder(r))));
                close();
            },
        }
    }
}

theorem rb_substitute_inorder(id: struct rb_node*, p: struct rb_node*, col: Color, l: RbTree, r: RbTree, replacement: struct rb_node*) {
    ensures rb_inorder(rb_substitute(RbTree::Node(id, p, col, l, r), replacement))
        == list::append(rb_inorder(l), List::Cons(replacement, rb_inorder(r))) by {
        reveal(rb_substitute(RbTree::Node(id, p, col, l, r), replacement));
        rewrite(rb_substitute(RbTree::Node(id, p, col, l, r), replacement),
            RbTree::Node(replacement, p, col, rb_reparent(l, replacement), rb_reparent(r, replacement)));
        reveal(rb_inorder(RbTree::Node(replacement, p, col, rb_reparent(l, replacement), rb_reparent(r, replacement))));
        rewrite(rb_inorder(RbTree::Node(replacement, p, col, rb_reparent(l, replacement), rb_reparent(r, replacement))),
            list::append(rb_inorder(rb_reparent(l, replacement)), List::Cons(replacement, rb_inorder(rb_reparent(r, replacement)))));
        apply(rb_reparent_preserves_inorder(l, replacement));
        apply(rb_reparent_preserves_inorder(r, replacement));
        rewrite(rb_inorder(rb_reparent(l, replacement)), rb_inorder(l));
        rewrite(rb_inorder(rb_reparent(r, replacement)), rb_inorder(r));
        close();
    }
}

void rb_replace_node(struct rb_node* victim, struct rb_node* new, struct rb_root* root) {
    consumes c: ctx_at(victim, root);
    consumes v: rb_at(victim);
    consumes new->__rb_parent_color;
    consumes new->rb_left;
    consumes new->rb_right;
    requires v.model != RbTree::Empty;
    requires rb_ctx_linked(v.model, c.model) == 1;
    requires new != 0;
    requires aligned(new, 8);
    produces after_c: ctx_at(new, root);
    produces after_t: rb_at(new);
    produces victim->__rb_parent_color;
    produces victim->rb_left;
    produces victim->rb_right;
    ensures after_c.model == old(c.model);
    ensures after_t.model == rb_substitute(old(v.model), new);
    ensures plug(after_c.model, after_t.model)
        == plug(old(c.model), rb_substitute(old(v.model), new));
    ensures rb_inorder(after_t.model)
        == list::append(rb_inorder(rb_left(old(v.model))),
            List::Cons(new, rb_inorder(rb_right(old(v.model)))));
} by {
    match v.model {
        RbTree::Empty => { close(); },
        RbTree::Node(id, p, col, lm, rm) => {
            have ctx_node_is(c.model, p) == 1 by {
                reveal(rb_ctx_linked(RbTree::Node(id, p, col, lm, rm), c.model));
                rewrite(ctx_node_is(c.model, p), rb_ctx_linked(RbTree::Node(id, p, col, lm, rm), c.model));
                rewrite(RbTree::Node(id, p, col, lm, rm), v.model);
                close();
            }
            have rb_substitute(old(v.model), new)
                == RbTree::Node(new, p, col, rb_reparent(lm, new), rb_reparent(rm, new)) by {
                rewrite(old(v.model), RbTree::Node(id, p, col, lm, rm));
                reveal(rb_substitute(RbTree::Node(id, p, col, lm, rm), new));
                close();
            }
            apply(rb_substitute_inorder(id, p, col, lm, rm, new));
            have rb_left(old(v.model)) == lm by {
                rewrite(old(v.model), RbTree::Node(id, p, col, lm, rm));
                reveal(rb_left(RbTree::Node(id, p, col, lm, rm)));
                close();
            }
            have rb_right(old(v.model)) == rm by {
                rewrite(old(v.model), RbTree::Node(id, p, col, lm, rm));
                reveal(rb_right(RbTree::Node(id, p, col, lm, rm)));
                close();
            }
            apply(rb_reparent_preserves_parent_is(lm, new));
            apply(rb_reparent_preserves_parent_is(rm, new));
            let { left: l, right: r } = unfold(v);
            step();
            step();
            have parent == p by close();
            have separate(memory(victim->rb_left), memory(new->__rb_parent_color)) by close();
            have separate(memory(victim->rb_left), memory(new->rb_right)) by close();
            have separate(memory(victim->rb_left), memory(new->rb_left)) by close();
            have separate(memory(victim->rb_right), memory(new->__rb_parent_color)) by close();
            have separate(memory(victim->rb_right), memory(new->rb_right)) by close();
            have separate(memory(victim->rb_right), memory(new->rb_left)) by close();
            have separate(memory(victim->__rb_parent_color), memory(new->__rb_parent_color)) by close();
            have separate(memory(victim->__rb_parent_color), memory(new->rb_right)) by close();
            have separate(memory(victim->__rb_parent_color), memory(new->rb_left)) by close();
            step_until(statement(2).entry);
            have new->__rb_parent_color == old(victim->__rb_parent_color) by close();
            have new->rb_left == old(victim->rb_left) by close();
            have new->rb_right == old(victim->rb_right) by close();
            have ((new->__rb_parent_color & ~3) as (struct rb_node *)) == p by close();
            have victim->rb_left == old(victim->rb_left) by close();
            have victim->rb_right == old(victim->rb_right) by close();
            let pending = fold(copied_node(new, p, old(victim->rb_left), old(victim->rb_right)), {
                color: col
            });
            match lm {
                RbTree::Empty => {
                    unfold(l);
                    have victim->rb_left == 0 by close();
                    let l_after = fold(rb_at(0), { model: RbTree::Empty });
                    have rb_reparent(lm, new) == RbTree::Empty by {
                        rewrite(lm, RbTree::Empty);
                        reveal(rb_reparent(RbTree::Empty, new));
                        close();
                    }
                    step();
                    step();
                    match rm {
                        RbTree::Empty => {
                            unfold(r);
                            have victim->rb_right == 0 by close();
                            let r_after = fold(rb_at(0), { model: RbTree::Empty });
                            have rb_reparent(rm, new) == RbTree::Empty by {
                                rewrite(rm, RbTree::Empty);
                                reveal(rb_reparent(RbTree::Empty, new));
                                close();
                            }
                            step();
                            step();
                            let { after: after_c } = step(__rb_change_child, { before: c });
                            unfold(pending);
                            let after_t = fold(rb_at(new), {
                                model: RbTree::Node(new, p, col, RbTree::Empty, RbTree::Empty),
                                left: l_after, right: r_after
                            });
                            step_until(function.exit);
                            close();
                        },
                        RbTree::Node(rid, rp, rcol, rl, rr) => {
                            let { left: rl_res, right: rr_res } = unfold(r);
                            have victim->rb_right != 0 by close();
                            let r_in = fold(rb_at(rid), {
                                model: RbTree::Node(rid, rp, rcol, rl, rr),
                                left: rl_res, right: rr_res
                            });
                            step();
                            let { after: r_after } = step(rb_set_parent, { before: r_in });
                            let { after: after_c } = step(__rb_change_child, { before: c });
                            unfold(pending);
                            let after_t = fold(rb_at(new), {
                                model: RbTree::Node(new, p, col, RbTree::Empty, rb_reparent(rm, new)),
                                left: l_after, right: r_after
                            });
                            step_until(function.exit);
                            close();
                        },
                    }
                },
                RbTree::Node(lid, lp, lcol, ll, lr) => {
                    let { left: ll_res, right: lr_res } = unfold(l);
                    have victim->rb_left != 0 by close();
                    let l_in = fold(rb_at(lid), {
                        model: RbTree::Node(lid, lp, lcol, ll, lr),
                        left: ll_res, right: lr_res
                    });
                    have separate(l_in, memory(victim->rb_right)) by close();
                    step();
                    have defined(victim->rb_right) by close();
                    let before_l = statement(2).statement(0).entry;
                    let { after: l_after } = step(rb_set_parent, { before: l_in });
                    have contains(at(before_l, l_in), statement(2).statement(0).footprint) by close();
                    apply(separation::contains_refl(memory(victim->rb_right)));
                    apply(separation::separate_restrict(at(before_l, l_in), memory(victim->rb_right), statement(2).statement(0).footprint, memory(victim->rb_right)));
                    have defined(victim->rb_right) by {
                        preserve(memory(victim->rb_right), statement(2).statement(0));
                    }
                    have victim->rb_right == at(before_l, victim->rb_right) by {
                        preserve(memory(victim->rb_right), statement(2).statement(0));
                    }
                    have victim->rb_right == old(victim->rb_right) by {
                        rewrite(victim->rb_right, at(before_l, victim->rb_right));
                        close();
                    }
                    match rm {
                        RbTree::Empty => {
                            unfold(r);
                            have victim->rb_right == 0 by close();
                            let r_after = fold(rb_at(0), { model: RbTree::Empty });
                            have rb_reparent(rm, new) == RbTree::Empty by {
                                rewrite(rm, RbTree::Empty);
                                reveal(rb_reparent(RbTree::Empty, new));
                                close();
                            }
                            step();
                            step();
                            let { after: after_c } = step(__rb_change_child, { before: c });
                            unfold(pending);
                            let after_t = fold(rb_at(new), {
                                model: RbTree::Node(new, p, col, rb_reparent(lm, new), RbTree::Empty),
                                left: l_after, right: r_after
                            });
                            step_until(function.exit);
                            close();
                        },
                        RbTree::Node(rid, rp, rcol, rl, rr) => {
                            let { left: rl_res, right: rr_res } = unfold(r);
                            have victim->rb_right != 0 by close();
                            let r_in = fold(rb_at(rid), {
                                model: RbTree::Node(rid, rp, rcol, rl, rr),
                                left: rl_res, right: rr_res
                            });
                            step();
                            let { after: r_after } = step(rb_set_parent, { before: r_in });
                            let { after: after_c } = step(__rb_change_child, { before: c });
                            unfold(pending);
                            let after_t = fold(rb_at(new), {
                                model: RbTree::Node(new, p, col, rb_reparent(lm, new), rb_reparent(rm, new)),
                                left: l_after, right: r_after
                            });
                            step_until(function.exit);
                            close();
                        },
                    }
                },
            }
        },
    }
}

void rb_replace_node_rcu(struct rb_node* victim, struct rb_node* new, struct rb_root* root) {
    consumes c: ctx_at(victim, root);
    consumes v: rb_at(victim);
    consumes new->__rb_parent_color;
    consumes new->rb_left;
    consumes new->rb_right;
    requires v.model != RbTree::Empty;
    requires rb_ctx_linked(v.model, c.model) == 1;
    requires new != 0;
    requires aligned(new, 8);
    produces after_c: ctx_at(new, root);
    produces after_t: rb_at(new);
    produces victim->__rb_parent_color;
    produces victim->rb_left;
    produces victim->rb_right;
    ensures after_c.model == old(c.model);
    ensures after_t.model == rb_substitute(old(v.model), new);
    ensures plug(after_c.model, after_t.model)
        == plug(old(c.model), rb_substitute(old(v.model), new));
    ensures rb_inorder(after_t.model)
        == list::append(rb_inorder(rb_left(old(v.model))),
            List::Cons(new, rb_inorder(rb_right(old(v.model)))));
} by {
    match v.model {
        RbTree::Empty => { close(); },
        RbTree::Node(id, p, col, lm, rm) => {
            have ctx_node_is(c.model, p) == 1 by {
                reveal(rb_ctx_linked(RbTree::Node(id, p, col, lm, rm), c.model));
                rewrite(ctx_node_is(c.model, p), rb_ctx_linked(RbTree::Node(id, p, col, lm, rm), c.model));
                rewrite(RbTree::Node(id, p, col, lm, rm), v.model);
                close();
            }
            have rb_substitute(old(v.model), new)
                == RbTree::Node(new, p, col, rb_reparent(lm, new), rb_reparent(rm, new)) by {
                rewrite(old(v.model), RbTree::Node(id, p, col, lm, rm));
                reveal(rb_substitute(RbTree::Node(id, p, col, lm, rm), new));
                close();
            }
            apply(rb_substitute_inorder(id, p, col, lm, rm, new));
            have rb_left(old(v.model)) == lm by {
                rewrite(old(v.model), RbTree::Node(id, p, col, lm, rm));
                reveal(rb_left(RbTree::Node(id, p, col, lm, rm)));
                close();
            }
            have rb_right(old(v.model)) == rm by {
                rewrite(old(v.model), RbTree::Node(id, p, col, lm, rm));
                reveal(rb_right(RbTree::Node(id, p, col, lm, rm)));
                close();
            }
            apply(rb_reparent_preserves_parent_is(lm, new));
            apply(rb_reparent_preserves_parent_is(rm, new));
            let { left: l, right: r } = unfold(v);
            step();
            step();
            have parent == p by close();
            have separate(memory(victim->rb_left), memory(new->__rb_parent_color)) by close();
            have separate(memory(victim->rb_left), memory(new->rb_right)) by close();
            have separate(memory(victim->rb_left), memory(new->rb_left)) by close();
            have separate(memory(victim->rb_right), memory(new->__rb_parent_color)) by close();
            have separate(memory(victim->rb_right), memory(new->rb_right)) by close();
            have separate(memory(victim->rb_right), memory(new->rb_left)) by close();
            have separate(memory(victim->__rb_parent_color), memory(new->__rb_parent_color)) by close();
            have separate(memory(victim->__rb_parent_color), memory(new->rb_right)) by close();
            have separate(memory(victim->__rb_parent_color), memory(new->rb_left)) by close();
            step_until(statement(2).entry);
            have new->__rb_parent_color == old(victim->__rb_parent_color) by close();
            have new->rb_left == old(victim->rb_left) by close();
            have new->rb_right == old(victim->rb_right) by close();
            have ((new->__rb_parent_color & ~3) as (struct rb_node *)) == p by close();
            have victim->rb_left == old(victim->rb_left) by close();
            have victim->rb_right == old(victim->rb_right) by close();
            let pending = fold(copied_node(new, p, old(victim->rb_left), old(victim->rb_right)), {
                color: col
            });
            match lm {
                RbTree::Empty => {
                    unfold(l);
                    have victim->rb_left == 0 by close();
                    let l_after = fold(rb_at(0), { model: RbTree::Empty });
                    have rb_reparent(lm, new) == RbTree::Empty by {
                        rewrite(lm, RbTree::Empty);
                        reveal(rb_reparent(RbTree::Empty, new));
                        close();
                    }
                    step();
                    step();
                    match rm {
                        RbTree::Empty => {
                            unfold(r);
                            have victim->rb_right == 0 by close();
                            let r_after = fold(rb_at(0), { model: RbTree::Empty });
                            have rb_reparent(rm, new) == RbTree::Empty by {
                                rewrite(rm, RbTree::Empty);
                                reveal(rb_reparent(RbTree::Empty, new));
                                close();
                            }
                            step();
                            step();
                            let { after: after_c } = step(__rb_change_child_rcu, { before: c });
                            unfold(pending);
                            let after_t = fold(rb_at(new), {
                                model: RbTree::Node(new, p, col, RbTree::Empty, RbTree::Empty),
                                left: l_after, right: r_after
                            });
                            step_until(function.exit);
                            close();
                        },
                        RbTree::Node(rid, rp, rcol, rl, rr) => {
                            let { left: rl_res, right: rr_res } = unfold(r);
                            have victim->rb_right != 0 by close();
                            let r_in = fold(rb_at(rid), {
                                model: RbTree::Node(rid, rp, rcol, rl, rr),
                                left: rl_res, right: rr_res
                            });
                            step();
                            let { after: r_after } = step(rb_set_parent, { before: r_in });
                            let { after: after_c } = step(__rb_change_child_rcu, { before: c });
                            unfold(pending);
                            let after_t = fold(rb_at(new), {
                                model: RbTree::Node(new, p, col, RbTree::Empty, rb_reparent(rm, new)),
                                left: l_after, right: r_after
                            });
                            step_until(function.exit);
                            close();
                        },
                    }
                },
                RbTree::Node(lid, lp, lcol, ll, lr) => {
                    let { left: ll_res, right: lr_res } = unfold(l);
                    have victim->rb_left != 0 by close();
                    let l_in = fold(rb_at(lid), {
                        model: RbTree::Node(lid, lp, lcol, ll, lr),
                        left: ll_res, right: lr_res
                    });
                    have separate(l_in, memory(victim->rb_right)) by close();
                    step();
                    have defined(victim->rb_right) by close();
                    let before_l = statement(2).statement(0).entry;
                    let { after: l_after } = step(rb_set_parent, { before: l_in });
                    have contains(at(before_l, l_in), statement(2).statement(0).footprint) by close();
                    apply(separation::contains_refl(memory(victim->rb_right)));
                    apply(separation::separate_restrict(at(before_l, l_in), memory(victim->rb_right), statement(2).statement(0).footprint, memory(victim->rb_right)));
                    have defined(victim->rb_right) by {
                        preserve(memory(victim->rb_right), statement(2).statement(0));
                    }
                    have victim->rb_right == at(before_l, victim->rb_right) by {
                        preserve(memory(victim->rb_right), statement(2).statement(0));
                    }
                    have victim->rb_right == old(victim->rb_right) by {
                        rewrite(victim->rb_right, at(before_l, victim->rb_right));
                        close();
                    }
                    match rm {
                        RbTree::Empty => {
                            unfold(r);
                            have victim->rb_right == 0 by close();
                            let r_after = fold(rb_at(0), { model: RbTree::Empty });
                            have rb_reparent(rm, new) == RbTree::Empty by {
                                rewrite(rm, RbTree::Empty);
                                reveal(rb_reparent(RbTree::Empty, new));
                                close();
                            }
                            step();
                            step();
                            let { after: after_c } = step(__rb_change_child_rcu, { before: c });
                            unfold(pending);
                            let after_t = fold(rb_at(new), {
                                model: RbTree::Node(new, p, col, rb_reparent(lm, new), RbTree::Empty),
                                left: l_after, right: r_after
                            });
                            step_until(function.exit);
                            close();
                        },
                        RbTree::Node(rid, rp, rcol, rl, rr) => {
                            let { left: rl_res, right: rr_res } = unfold(r);
                            have victim->rb_right != 0 by close();
                            let r_in = fold(rb_at(rid), {
                                model: RbTree::Node(rid, rp, rcol, rl, rr),
                                left: rl_res, right: rr_res
                            });
                            step();
                            let { after: r_after } = step(rb_set_parent, { before: r_in });
                            let { after: after_c } = step(__rb_change_child_rcu, { before: c });
                            unfold(pending);
                            let after_t = fold(rb_at(new), {
                                model: RbTree::Node(new, p, col, rb_reparent(lm, new), rb_reparent(rm, new)),
                                left: l_after, right: r_after
                            });
                            step_until(function.exit);
                            close();
                        },
                    }
                },
            }
        },
    }
}
