import click::integer;

verifying "inputs/lib/rbtree.c";
import "rbtree_base.click";

struct rb_node* rb_red_parent(struct rb_node* red) {
    views red->__rb_parent_color;
    requires red != 0;
    requires (red->__rb_parent_color & 1) == 0;
    requires red->__rb_parent_color == address((red->__rb_parent_color & ~3) as (struct rb_node *));
    ensures result == ((red->__rb_parent_color & ~3) as (struct rb_node *));
} by {
    step_until(function.exit);
    close();
}

void rb_set_black(struct rb_node* rb) {
    consumes before: rb_at(rb);
    requires rb != 0;
    requires (rb->__rb_parent_color & 1) == 0;
    produces after: rb_at(rb);
    ensures after.model == rb_recolor(old(before.model), Color::Black);
} by {
    match before.model {
        RbTree::Empty => {
            unfold(before);
            close();
        },
        RbTree::Node(node, parent, color, lm, rm) => {
            let { left: left, right: right } = unfold(before);
            step_until(function.exit);
            have (address(parent) & 7u64) == 0u64 by close();
            apply(integer::uint64_mask_subset(address(parent), 7u64, 1u64));
            apply(integer::uint64_mask_subset(address(parent), 7u64, 3u64));
            have old(rb->__rb_parent_color) == address(parent) by {
                rewrite(old(rb->__rb_parent_color), address(parent) + (old(rb->__rb_parent_color) & 1));
                rewrite(old(rb->__rb_parent_color) & 1, 0);
                close();
            }
            have rb->__rb_parent_color == ((address(parent) + 1u64) as uint64) by {
                rewrite(rb->__rb_parent_color, (old(rb->__rb_parent_color) + 1u64) as uint64);
                rewrite(old(rb->__rb_parent_color), address(parent));
                close();
            }
            apply(integer::uint64_or_disjoint(address(parent), 1u64));
            apply(integer::uint64_and_or(address(parent), 1u64, 1u64));
            have (rb->__rb_parent_color & 1u64) == 1u64 by {
                rewrite(rb->__rb_parent_color, (address(parent) + 1u64) as uint64);
                rewrite((address(parent) + 1u64) as uint64, address(parent) | 1u64);
                rewrite((address(parent) | 1u64) & 1u64, (address(parent) & 1u64) | (1u64 & 1u64));
                close();
            }
            have (rb->__rb_parent_color & 1) == color_bit(Color::Black) by {
                reveal(color_bit(Color::Black));
                close();
            }
            have rb->__rb_parent_color == address(parent) + (rb->__rb_parent_color & 1) by {
                rewrite(rb->__rb_parent_color & 1u64, 1u64);
                close();
            }
            have ((address(parent) + 1) & ~3) == address(parent) by {
                deduce(aligned(parent, 8));
            }
            have (rb->__rb_parent_color & ~3) == address(parent) by {
                rewrite(rb->__rb_parent_color, (address(parent) + 1u64) as uint64);
                close();
            }
            have (old(rb->__rb_parent_color) & ~3) == address(parent) by {
                rewrite(old(rb->__rb_parent_color), address(parent));
                deduce(aligned(parent, 8));
            }
            have (rb->__rb_parent_color & ~3) == (old(rb->__rb_parent_color) & ~3) by close();
            have (((old(rb->__rb_parent_color) + 1u64) as uint64) & ~3) == (old(rb->__rb_parent_color) & ~3) by {
                rewrite(old(rb->__rb_parent_color), address(parent));
                close();
            }
            have ((rb->__rb_parent_color & ~3) as (struct rb_node *)) == old(((rb->__rb_parent_color & ~3) as (struct rb_node *))) by close();
            have ((rb->__rb_parent_color & ~3) as (struct rb_node *)) == parent by {
                rewrite(((rb->__rb_parent_color & ~3) as (struct rb_node *)), old(((rb->__rb_parent_color & ~3) as (struct rb_node *))));
                close();
            }
            let after = fold(rb_at(rb), {
                model: RbTree::Node(node, parent, Color::Black, lm, rm),
                left: left,
                right: right
            });
            have rb_recolor(old(before.model), Color::Black) == RbTree::Node(node, parent, Color::Black, lm, rm) by {
                rewrite(old(before.model), RbTree::Node(node, parent, color, lm, rm));
                reveal(rb_recolor(RbTree::Node(node, parent, color, lm, rm), Color::Black));
                close();
            }
            close();
        },
    }
}

void rb_set_parent(struct rb_node* rb, struct rb_node* p) {
    consumes before: rb_at(rb);
    requires rb != 0;
    requires aligned(p, 8);
    produces after: rb_at(rb);
    ensures after.model == rb_reparent(old(before.model), p);
} by {
    match before.model {
        RbTree::Empty => {
            unfold(before);
            close();
        },
        RbTree::Node(node, parent, color, lm, rm) => {
            let { left: left, right: right } = unfold(before);
            step_until(function.exit);
            have (address(p) & 7u64) == 0u64 by close();
            apply(integer::uint64_mask_subset(address(p), 7u64, 1u64));
            apply(integer::uint64_mask_subset(address(p), 7u64, 3u64));
            apply(integer::uint64_or_masked(address(p), old(rb->__rb_parent_color), 1u64));
            apply(integer::uint64_and_or(address(p), old(rb->__rb_parent_color) & 1u64, 1u64));
            apply(integer::uint64_and_associate(old(rb->__rb_parent_color), 1u64, 1u64));
            have (1u64 & 1u64) == 1u64 by close();
            have ((old(rb->__rb_parent_color) & 1u64) & 1u64) == (old(rb->__rb_parent_color) & 1u64) by {
                rewrite(((old(rb->__rb_parent_color) & 1u64) & 1u64), (old(rb->__rb_parent_color) & (1u64 & 1u64)));
                rewrite(1u64 & 1u64, 1u64);
                close();
            }
            apply(integer::uint64_or_zero(old(rb->__rb_parent_color) & 1u64));
            have rb->__rb_parent_color == address(p) + (old(rb->__rb_parent_color) & 1u64) by close();
            have (rb->__rb_parent_color & 1u64) == (old(rb->__rb_parent_color) & 1u64) by {
                rewrite(rb->__rb_parent_color, address(p) + (old(rb->__rb_parent_color) & 1u64));
                rewrite(address(p) + (old(rb->__rb_parent_color) & 1u64), address(p) | (old(rb->__rb_parent_color) & 1u64));
                rewrite((address(p) | (old(rb->__rb_parent_color) & 1u64)) & 1u64,
                        (address(p) & 1u64) | ((old(rb->__rb_parent_color) & 1u64) & 1u64));
                rewrite(address(p) & 1u64, 0u64);
                rewrite(((old(rb->__rb_parent_color) & 1u64) & 1u64), (old(rb->__rb_parent_color) & 1u64));
                close();
            }
            have (rb->__rb_parent_color & 1u64) == color_bit(color) by {
                rewrite(rb->__rb_parent_color & 1u64, old(rb->__rb_parent_color) & 1u64);
                close();
            }
            have rb->__rb_parent_color == address(p) + (rb->__rb_parent_color & 1) by {
                rewrite(rb->__rb_parent_color & 1u64, old(rb->__rb_parent_color) & 1u64);
                close();
            }
            have aligned(p, 4) by { deduce(aligned(p, 8)); }
            have rb->__rb_parent_color == (address(p) | (old(rb->__rb_parent_color) & 1u64)) by {
                rewrite(rb->__rb_parent_color, address(p) + (old(rb->__rb_parent_color) & 1u64));
                close();
            }
            have ((rb->__rb_parent_color & ~3) as (struct rb_node *)) == p by close();
            let after = fold(rb_at(rb), {
                model: RbTree::Node(node, p, color, lm, rm),
                left: left,
                right: right
            });
            have rb_reparent(old(before.model), p) == RbTree::Node(node, p, color, lm, rm) by {
                rewrite(old(before.model), RbTree::Node(node, parent, color, lm, rm));
                reveal(rb_reparent(RbTree::Node(node, parent, color, lm, rm), p));
                close();
            }
            close();
        },
    }
}

void rb_set_parent_color(struct rb_node* rb, struct rb_node* p, int32 color) {
    owns rb->__rb_parent_color;
    requires rb != 0;
    requires aligned(p, 8);
    requires 0 <= color;
    requires color <= 1;
    ensures rb->__rb_parent_color == address(p) + color;
    ensures ((rb->__rb_parent_color & ~3) as (struct rb_node *)) == p;
    ensures (rb->__rb_parent_color & 1) == color;
} by {
    have aligned(p, 4) by { deduce(aligned(p, 8)); }
    step_until(function.exit);
    if color == 0 {
        have rb->__rb_parent_color == address(p) by {
            rewrite(rb->__rb_parent_color, (address(p) + (color as uint64)) as uint64);
            rewrite(color, 0);
            close();
        }
        have rb->__rb_parent_color == address(p) + color by {
            rewrite(color, 0);
            close();
        }
        have (address(p) & 7u64) == 0u64 by close();
        apply(integer::uint64_mask_subset(address(p), 7u64, 1u64));
        have (rb->__rb_parent_color & 1) == color by {
            rewrite(rb->__rb_parent_color, address(p));
            rewrite(color, 0);
            close();
        }
        have ((rb->__rb_parent_color & ~3) as (struct rb_node *)) == p by close();
        close();
    } else {
        have color == 1 by { deduce(0 <= color, color <= 1, not(color == 0)); }
        have rb->__rb_parent_color == ((address(p) + 1u64) as uint64) by {
            rewrite(rb->__rb_parent_color, (address(p) + (color as uint64)) as uint64);
            rewrite(color, 1);
            close();
        }
        have rb->__rb_parent_color == address(p) + color by {
            rewrite(color, 1);
            close();
        }
        have (address(p) & 7u64) == 0u64 by close();
        apply(integer::uint64_mask_subset(address(p), 7u64, 1u64));
        apply(integer::uint64_or_disjoint(address(p), 1u64));
        have rb->__rb_parent_color == (address(p) | 1u64) by {
            rewrite(rb->__rb_parent_color, (address(p) + 1u64) as uint64);
            close();
        }
        have ((rb->__rb_parent_color & ~3) as (struct rb_node *)) == p by close();
        apply(integer::uint64_and_or(address(p), 1u64, 1u64));
        have (rb->__rb_parent_color & 1u64) == 1u64 by {
            rewrite(rb->__rb_parent_color, address(p) | 1u64);
            rewrite((address(p) | 1u64) & 1u64, (address(p) & 1u64) | (1u64 & 1u64));
            close();
        }
        have (rb->__rb_parent_color & 1) == color by {
            rewrite(color, 1);
            close();
        }
        close();
    }
}

void dummy_copy(struct rb_node* old, struct rb_node* new) {
    ensures true;
} by {
    step_until(function.exit);
    close();
}

void dummy_propagate(struct rb_node* node, struct rb_node* stop) {
    ensures true;
} by {
    step_until(function.exit);
    close();
}

void dummy_rotate(struct rb_node* old, struct rb_node* new) {
    ensures true;
} by {
    step_until(function.exit);
    close();
}

theorem helpers_ctx_top_eq(p: struct rb_node*) {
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

theorem helpers_ctx_left_eq(id: struct rb_node*, gp: struct rb_node*, c: Color, sib: RbTree, up: Context, p: struct rb_node*) {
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

theorem helpers_ctx_right_eq(id: struct rb_node*, gp: struct rb_node*, c: Color, sib: RbTree, up: Context, p: struct rb_node*) {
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

void __rb_change_child(struct rb_node* old, struct rb_node* new,
                       struct rb_node* parent, struct rb_root* root) {
    consumes before: ctx_at(old, root);
    owns old->__rb_parent_color;
    requires old != 0;
    requires ctx_node_is(before.model, parent) == 1;
    produces after: ctx_at(new, root);
    ensures after.model == old(before.model);
    ensures old->__rb_parent_color == old(old->__rb_parent_color);
    ensures ((old->__rb_parent_color & ~3) as (struct rb_node *))
        == old((old->__rb_parent_color & ~3) as (struct rb_node *));
} by {
    match before.model {
        Context::Top => {
            have parent == 0 by {
                apply(helpers_ctx_top_eq(parent));
                close();
            }
            unfold(before);
            have separate(memory(root->rb_node), memory(old->__rb_parent_color)) by close();
            step_until(function.exit);
            have root->rb_node == new by close();
            have separate(statement(0).statement(1).footprint, memory(old->__rb_parent_color)) by {
                deduce(at(statement(0).entry, separate(memory(root->rb_node), memory(old->__rb_parent_color))));
            }
            have old->__rb_parent_color == at(statement(0).entry, old->__rb_parent_color) by {
                preserve(memory(old->__rb_parent_color), statement(0).statement(1));
            }
            have load<uint64 *>(old) == at(statement(0).entry, load<uint64 *>(old)) by {
                preserve(memory(old->__rb_parent_color), statement(0).statement(1));
            }
            let after = fold(ctx_at(new, root), { model: Context::Top });
            close();
        },
        Context::Left(identity, grandparent, color, sibling_model, outer_model) => {
            have parent == identity by {
                apply(helpers_ctx_left_eq(identity, grandparent, color, sibling_model, outer_model, parent));
                close();
            }
            let { sibling: sibling, up: outer } = unfold(before);
            have separate(memory(parent->rb_left), memory(identity->__rb_parent_color)) by {
                rewrite(parent, identity);
                close();
            }
            have separate(memory(parent->rb_left), memory(old->__rb_parent_color)) by close();
            step_until(function.exit);
            have parent->rb_left == new by close();
            have separate(statement(0).statement(0).statement(0).footprint, memory(old->__rb_parent_color)) by {
                deduce(at(statement(0).entry, separate(memory(parent->rb_left), memory(old->__rb_parent_color))));
            }
            have old->__rb_parent_color == at(statement(0).entry, old->__rb_parent_color) by {
                preserve(memory(old->__rb_parent_color), statement(0).statement(0).statement(0));
            }
            have load<uint64 *>(old) == at(statement(0).entry, load<uint64 *>(old)) by {
                preserve(memory(old->__rb_parent_color), statement(0).statement(0).statement(0));
            }
            have separate(statement(0).statement(0).statement(0).footprint, memory(identity->__rb_parent_color)) by close();
            have identity->__rb_parent_color == at(statement(0).entry, identity->__rb_parent_color) by {
                preserve(memory(identity->__rb_parent_color), statement(0).statement(0).statement(0));
            }
            have ((identity->__rb_parent_color & ~3) as (struct rb_node *)) == grandparent by {
                rewrite(identity->__rb_parent_color, at(statement(0).entry, identity->__rb_parent_color));
                close();
            }
            let after = fold(ctx_at(new, root), {
                model: Context::Left(identity, grandparent, color, sibling_model, outer_model),
                sibling: sibling, up: outer
            });
            close();
        },
        Context::Right(identity, grandparent, color, sibling_model, outer_model) => {
            have parent == identity by {
                apply(helpers_ctx_right_eq(identity, grandparent, color, sibling_model, outer_model, parent));
                close();
            }
            let { sibling: sibling, up: outer } = unfold(before);
            match sibling_model {
                RbTree::Empty => {
                    unfold(sibling);
                    have parent->rb_left == 0 by {
                        rewrite(parent, identity);
                        close();
                    }
                    have parent->rb_left != old by close();
                    let sibling = fold(rb_at(identity->rb_left), { model: RbTree::Empty });
                    have separate(memory(parent->rb_right), memory(identity->__rb_parent_color)) by {
                        rewrite(parent, identity);
                        close();
                    }
                    have separate(memory(parent->rb_right), memory(old->__rb_parent_color)) by close();
                    step_until(function.exit);
                    have parent->rb_right == new by close();
                    have separate(statement(0).statement(0).statement(1).footprint, memory(old->__rb_parent_color)) by {
                        deduce(at(statement(0).entry, separate(memory(parent->rb_right), memory(old->__rb_parent_color))));
                    }
                    have old->__rb_parent_color == at(statement(0).entry, old->__rb_parent_color) by {
                        preserve(memory(old->__rb_parent_color), statement(0).statement(0).statement(1));
                    }
                    have load<uint64 *>(old) == at(statement(0).entry, load<uint64 *>(old)) by {
                        preserve(memory(old->__rb_parent_color), statement(0).statement(0).statement(1));
                    }
                    have separate(statement(0).statement(0).statement(1).footprint, memory(identity->__rb_parent_color)) by close();
                    have identity->__rb_parent_color == at(statement(0).entry, identity->__rb_parent_color) by {
                        preserve(memory(identity->__rb_parent_color), statement(0).statement(0).statement(1));
                    }
                    have ((identity->__rb_parent_color & ~3) as (struct rb_node *)) == grandparent by {
                        rewrite(identity->__rb_parent_color, at(statement(0).entry, identity->__rb_parent_color));
                        close();
                    }
                    let after = fold(ctx_at(new, root), {
                        model: Context::Right(identity, grandparent, color, RbTree::Empty, outer_model),
                        sibling: sibling, up: outer
                    });
                    close();
                },
                RbTree::Node(sid, sp, scol, sl, sr) => {
                    let { left: sl_res, right: sr_res } = unfold(sibling);
                    have separate(memory(identity->rb_left->__rb_parent_color), memory(old->__rb_parent_color)) by close();
                    have parent->rb_left != old by {
                        rewrite(parent, identity);
                        close();
                    }
                    let sibling = fold(rb_at(identity->rb_left), {
                        model: RbTree::Node(sid, sp, scol, sl, sr),
                        left: sl_res, right: sr_res
                    });
                    have separate(memory(parent->rb_right), memory(identity->__rb_parent_color)) by {
                        rewrite(parent, identity);
                        close();
                    }
                    have separate(memory(parent->rb_right), memory(old->__rb_parent_color)) by close();
                    step_until(function.exit);
                    have parent->rb_right == new by close();
                    have separate(statement(0).statement(0).statement(1).footprint, memory(old->__rb_parent_color)) by {
                        deduce(at(statement(0).entry, separate(memory(parent->rb_right), memory(old->__rb_parent_color))));
                    }
                    have old->__rb_parent_color == at(statement(0).entry, old->__rb_parent_color) by {
                        preserve(memory(old->__rb_parent_color), statement(0).statement(0).statement(1));
                    }
                    have load<uint64 *>(old) == at(statement(0).entry, load<uint64 *>(old)) by {
                        preserve(memory(old->__rb_parent_color), statement(0).statement(0).statement(1));
                    }
                    have separate(statement(0).statement(0).statement(1).footprint, memory(identity->__rb_parent_color)) by close();
                    have identity->__rb_parent_color == at(statement(0).entry, identity->__rb_parent_color) by {
                        preserve(memory(identity->__rb_parent_color), statement(0).statement(0).statement(1));
                    }
                    have ((identity->__rb_parent_color & ~3) as (struct rb_node *)) == grandparent by {
                        rewrite(identity->__rb_parent_color, at(statement(0).entry, identity->__rb_parent_color));
                        close();
                    }
                    let after = fold(ctx_at(new, root), {
                        model: Context::Right(identity, grandparent, color, sibling_model, outer_model),
                        sibling: sibling, up: outer
                    });
                    close();
                },
            }
        },
    }
}

void __rb_change_child_rcu(struct rb_node* old, struct rb_node* new,
                           struct rb_node* parent, struct rb_root* root) {
    consumes before: ctx_at(old, root);
    owns old->__rb_parent_color;
    requires old != 0;
    requires ctx_node_is(before.model, parent) == 1;
    produces after: ctx_at(new, root);
    ensures after.model == old(before.model);
    ensures old->__rb_parent_color == old(old->__rb_parent_color);
    ensures ((old->__rb_parent_color & ~3) as (struct rb_node *))
        == old((old->__rb_parent_color & ~3) as (struct rb_node *));
} by {
    match before.model {
        Context::Top => {
            have parent == 0 by {
                apply(helpers_ctx_top_eq(parent));
                close();
            }
            unfold(before);
            have separate(memory(root->rb_node), memory(old->__rb_parent_color)) by close();
            step_until(statement(0).statement(1).statement(2).entry);
            let { result: is_const } = step();
            if is_const == 0 {
                step_until(function.exit);
                have root->rb_node == new by close();
                have separate(statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).footprint, memory(old->__rb_parent_color)) by close();
                have at(statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).exit, load<uint64 *>(old))
                    == at(statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).entry, load<uint64 *>(old)) by {
                    preserve(memory(old->__rb_parent_color), statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0));
                }
                have load<uint64 *>(old) == old(load<uint64 *>(old)) by close();
                let after = fold(ctx_at(new, root), { model: Context::Top });
                close();
            } else {
                if new == 0 {
                    step_until(function.exit);
                    have root->rb_node == new by close();
                    have separate(statement(0).statement(1).statement(2).statement(0).statement(1).statement(0).footprint, memory(old->__rb_parent_color)) by close();
                    have at(statement(0).statement(1).statement(2).statement(0).statement(1).statement(0).exit, load<uint64 *>(old))
                        == at(statement(0).statement(1).statement(2).statement(0).statement(1).statement(0).entry, load<uint64 *>(old)) by {
                        preserve(memory(old->__rb_parent_color), statement(0).statement(1).statement(2).statement(0).statement(1).statement(0));
                    }
                    have load<uint64 *>(old) == old(load<uint64 *>(old)) by close();
                    let after = fold(ctx_at(new, root), { model: Context::Top });
                    close();
                } else {
                    step_until(function.exit);
                    have root->rb_node == new by close();
                    have separate(statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).footprint, memory(old->__rb_parent_color)) by close();
                    have at(statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).exit, load<uint64 *>(old))
                        == at(statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).entry, load<uint64 *>(old)) by {
                        preserve(memory(old->__rb_parent_color), statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0));
                    }
                    have load<uint64 *>(old) == old(load<uint64 *>(old)) by close();
                    let after = fold(ctx_at(new, root), { model: Context::Top });
                    close();
                }
            }
        },
        Context::Left(identity, grandparent, color, sibling_model, outer_model) => {
            have parent == identity by {
                apply(helpers_ctx_left_eq(identity, grandparent, color, sibling_model, outer_model, parent));
                close();
            }
            let { sibling: sibling, up: outer } = unfold(before);
            have separate(memory(parent->rb_left), memory(identity->__rb_parent_color)) by {
                rewrite(parent, identity);
                close();
            }
            have separate(memory(parent->rb_left), memory(old->__rb_parent_color)) by close();
            step_until(statement(0).statement(0).statement(0).statement(2).entry);
            let { result: is_const } = step();
            if is_const == 0 {
                step_until(function.exit);
                have parent->rb_left == new by close();
                have separate(statement(0).statement(0).statement(0).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).footprint, memory(old->__rb_parent_color)) by close();
                have at(statement(0).statement(0).statement(0).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).exit, load<uint64 *>(old))
                    == at(statement(0).statement(0).statement(0).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).entry, load<uint64 *>(old)) by {
                    preserve(memory(old->__rb_parent_color), statement(0).statement(0).statement(0).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0));
                }
                have load<uint64 *>(old) == old(load<uint64 *>(old)) by close();
                have separate(statement(0).statement(0).statement(0).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).footprint, memory(identity->__rb_parent_color)) by close();
                have at(statement(0).statement(0).statement(0).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).exit, identity->__rb_parent_color)
                    == at(statement(0).statement(0).statement(0).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).entry, identity->__rb_parent_color) by {
                    preserve(memory(identity->__rb_parent_color), statement(0).statement(0).statement(0).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0));
                }
                have ((identity->__rb_parent_color & ~3) as (struct rb_node *)) == grandparent by {
                    rewrite(identity->__rb_parent_color, at(statement(0).entry, identity->__rb_parent_color));
                    close();
                }
                let after = fold(ctx_at(new, root), {
                    model: Context::Left(identity, grandparent, color, sibling_model, outer_model),
                    sibling: sibling, up: outer
                });
                close();
            } else {
                if new == 0 {
                    step_until(function.exit);
                    have parent->rb_left == new by close();
                    have separate(statement(0).statement(0).statement(0).statement(2).statement(0).statement(1).statement(0).footprint, memory(old->__rb_parent_color)) by close();
                    have at(statement(0).statement(0).statement(0).statement(2).statement(0).statement(1).statement(0).exit, load<uint64 *>(old))
                        == at(statement(0).statement(0).statement(0).statement(2).statement(0).statement(1).statement(0).entry, load<uint64 *>(old)) by {
                        preserve(memory(old->__rb_parent_color), statement(0).statement(0).statement(0).statement(2).statement(0).statement(1).statement(0));
                    }
                    have load<uint64 *>(old) == old(load<uint64 *>(old)) by close();
                    have separate(statement(0).statement(0).statement(0).statement(2).statement(0).statement(1).statement(0).footprint, memory(identity->__rb_parent_color)) by close();
                    have at(statement(0).statement(0).statement(0).statement(2).statement(0).statement(1).statement(0).exit, identity->__rb_parent_color)
                        == at(statement(0).statement(0).statement(0).statement(2).statement(0).statement(1).statement(0).entry, identity->__rb_parent_color) by {
                        preserve(memory(identity->__rb_parent_color), statement(0).statement(0).statement(0).statement(2).statement(0).statement(1).statement(0));
                    }
                    have ((identity->__rb_parent_color & ~3) as (struct rb_node *)) == grandparent by {
                        rewrite(identity->__rb_parent_color, at(statement(0).entry, identity->__rb_parent_color));
                        close();
                    }
                    let after = fold(ctx_at(new, root), {
                        model: Context::Left(identity, grandparent, color, sibling_model, outer_model),
                        sibling: sibling, up: outer
                    });
                    close();
                } else {
                    step_until(function.exit);
                    have parent->rb_left == new by close();
                    have separate(statement(0).statement(0).statement(0).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).footprint, memory(old->__rb_parent_color)) by close();
                    have at(statement(0).statement(0).statement(0).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).exit, load<uint64 *>(old))
                        == at(statement(0).statement(0).statement(0).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).entry, load<uint64 *>(old)) by {
                        preserve(memory(old->__rb_parent_color), statement(0).statement(0).statement(0).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0));
                    }
                    have load<uint64 *>(old) == old(load<uint64 *>(old)) by close();
                    have separate(statement(0).statement(0).statement(0).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).footprint, memory(identity->__rb_parent_color)) by close();
                    have at(statement(0).statement(0).statement(0).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).exit, identity->__rb_parent_color)
                        == at(statement(0).statement(0).statement(0).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).entry, identity->__rb_parent_color) by {
                        preserve(memory(identity->__rb_parent_color), statement(0).statement(0).statement(0).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0));
                    }
                    have ((identity->__rb_parent_color & ~3) as (struct rb_node *)) == grandparent by {
                        rewrite(identity->__rb_parent_color, at(statement(0).entry, identity->__rb_parent_color));
                        close();
                    }
                    let after = fold(ctx_at(new, root), {
                        model: Context::Left(identity, grandparent, color, sibling_model, outer_model),
                        sibling: sibling, up: outer
                    });
                    close();
                }
            }
        },
        Context::Right(identity, grandparent, color, sibling_model, outer_model) => {
            have parent == identity by {
                apply(helpers_ctx_right_eq(identity, grandparent, color, sibling_model, outer_model, parent));
                close();
            }
            let { sibling: sibling, up: outer } = unfold(before);
            match sibling_model {
                RbTree::Empty => {
                    unfold(sibling);
                    have parent->rb_left == 0 by {
                        rewrite(parent, identity);
                        close();
                    }
                    have parent->rb_left != old by close();
                    let sibling = fold(rb_at(identity->rb_left), { model: RbTree::Empty });
                    have separate(memory(parent->rb_right), memory(identity->__rb_parent_color)) by {
                        rewrite(parent, identity);
                        close();
                    }
                    have separate(memory(parent->rb_right), memory(old->__rb_parent_color)) by close();
                    step_until(statement(0).statement(0).statement(1).statement(2).entry);
                    let { result: is_const } = step();
                    if is_const == 0 {
                        step_until(function.exit);
                        have parent->rb_right == new by close();
                        have separate(statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).footprint, memory(old->__rb_parent_color)) by close();
                        have at(statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).exit, load<uint64 *>(old))
                            == at(statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).entry, load<uint64 *>(old)) by {
                            preserve(memory(old->__rb_parent_color), statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0));
                        }
                        have load<uint64 *>(old) == old(load<uint64 *>(old)) by close();
                        have separate(statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).footprint, memory(identity->__rb_parent_color)) by close();
                        have at(statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).exit, identity->__rb_parent_color)
                            == at(statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).entry, identity->__rb_parent_color) by {
                            preserve(memory(identity->__rb_parent_color), statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0));
                        }
                        have ((identity->__rb_parent_color & ~3) as (struct rb_node *)) == grandparent by {
                            rewrite(identity->__rb_parent_color, at(statement(0).entry, identity->__rb_parent_color));
                            close();
                        }
                        let after = fold(ctx_at(new, root), {
                            model: Context::Right(identity, grandparent, color, RbTree::Empty, outer_model),
                            sibling: sibling, up: outer
                        });
                        close();
                    } else {
                        if new == 0 {
                            step_until(function.exit);
                            have parent->rb_right == new by close();
                            have separate(statement(0).statement(0).statement(1).statement(2).statement(0).statement(1).statement(0).footprint, memory(old->__rb_parent_color)) by close();
                            have at(statement(0).statement(0).statement(1).statement(2).statement(0).statement(1).statement(0).exit, load<uint64 *>(old))
                                == at(statement(0).statement(0).statement(1).statement(2).statement(0).statement(1).statement(0).entry, load<uint64 *>(old)) by {
                                preserve(memory(old->__rb_parent_color), statement(0).statement(0).statement(1).statement(2).statement(0).statement(1).statement(0));
                            }
                            have load<uint64 *>(old) == old(load<uint64 *>(old)) by close();
                            have separate(statement(0).statement(0).statement(1).statement(2).statement(0).statement(1).statement(0).footprint, memory(identity->__rb_parent_color)) by close();
                            have at(statement(0).statement(0).statement(1).statement(2).statement(0).statement(1).statement(0).exit, identity->__rb_parent_color)
                                == at(statement(0).statement(0).statement(1).statement(2).statement(0).statement(1).statement(0).entry, identity->__rb_parent_color) by {
                                preserve(memory(identity->__rb_parent_color), statement(0).statement(0).statement(1).statement(2).statement(0).statement(1).statement(0));
                            }
                            have ((identity->__rb_parent_color & ~3) as (struct rb_node *)) == grandparent by {
                                rewrite(identity->__rb_parent_color, at(statement(0).entry, identity->__rb_parent_color));
                                close();
                            }
                            let after = fold(ctx_at(new, root), {
                                model: Context::Right(identity, grandparent, color, RbTree::Empty, outer_model),
                                sibling: sibling, up: outer
                            });
                            close();
                        } else {
                            step_until(function.exit);
                            have parent->rb_right == new by close();
                            have separate(statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).footprint, memory(old->__rb_parent_color)) by close();
                            have at(statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).exit, load<uint64 *>(old))
                                == at(statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).entry, load<uint64 *>(old)) by {
                                preserve(memory(old->__rb_parent_color), statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0));
                            }
                            have load<uint64 *>(old) == old(load<uint64 *>(old)) by close();
                            have separate(statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).footprint, memory(identity->__rb_parent_color)) by close();
                            have at(statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).exit, identity->__rb_parent_color)
                                == at(statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).entry, identity->__rb_parent_color) by {
                                preserve(memory(identity->__rb_parent_color), statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0));
                            }
                            have ((identity->__rb_parent_color & ~3) as (struct rb_node *)) == grandparent by {
                                rewrite(identity->__rb_parent_color, at(statement(0).entry, identity->__rb_parent_color));
                                close();
                            }
                            let after = fold(ctx_at(new, root), {
                                model: Context::Right(identity, grandparent, color, RbTree::Empty, outer_model),
                                sibling: sibling, up: outer
                            });
                            close();
                        }
                    }
                },
                RbTree::Node(sid, sp, scol, sl, sr) => {
                    let { left: sl_res, right: sr_res } = unfold(sibling);
                    have separate(memory(identity->rb_left->__rb_parent_color), memory(old->__rb_parent_color)) by close();
                    have parent->rb_left != old by {
                        rewrite(parent, identity);
                        close();
                    }
                    let sibling = fold(rb_at(identity->rb_left), {
                        model: RbTree::Node(sid, sp, scol, sl, sr),
                        left: sl_res, right: sr_res
                    });
                    have separate(memory(parent->rb_right), memory(identity->__rb_parent_color)) by {
                        rewrite(parent, identity);
                        close();
                    }
                    have separate(memory(parent->rb_right), memory(old->__rb_parent_color)) by close();
                    step_until(statement(0).statement(0).statement(1).statement(2).entry);
                    let { result: is_const } = step();
                    if is_const == 0 {
                        step_until(function.exit);
                        have parent->rb_right == new by close();
                        have separate(statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).footprint, memory(old->__rb_parent_color)) by close();
                        have at(statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).exit, load<uint64 *>(old))
                            == at(statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).entry, load<uint64 *>(old)) by {
                            preserve(memory(old->__rb_parent_color), statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0));
                        }
                        have load<uint64 *>(old) == old(load<uint64 *>(old)) by close();
                        have separate(statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).footprint, memory(identity->__rb_parent_color)) by close();
                        have at(statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).exit, identity->__rb_parent_color)
                            == at(statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).entry, identity->__rb_parent_color) by {
                            preserve(memory(identity->__rb_parent_color), statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0));
                        }
                        have ((identity->__rb_parent_color & ~3) as (struct rb_node *)) == grandparent by {
                            rewrite(identity->__rb_parent_color, at(statement(0).entry, identity->__rb_parent_color));
                            close();
                        }
                        let after = fold(ctx_at(new, root), {
                            model: Context::Right(identity, grandparent, color, sibling_model, outer_model),
                            sibling: sibling, up: outer
                        });
                        close();
                    } else {
                        if new == 0 {
                            step_until(function.exit);
                            have parent->rb_right == new by close();
                            have separate(statement(0).statement(0).statement(1).statement(2).statement(0).statement(1).statement(0).footprint, memory(old->__rb_parent_color)) by close();
                            have at(statement(0).statement(0).statement(1).statement(2).statement(0).statement(1).statement(0).exit, load<uint64 *>(old))
                                == at(statement(0).statement(0).statement(1).statement(2).statement(0).statement(1).statement(0).entry, load<uint64 *>(old)) by {
                                preserve(memory(old->__rb_parent_color), statement(0).statement(0).statement(1).statement(2).statement(0).statement(1).statement(0));
                            }
                            have load<uint64 *>(old) == old(load<uint64 *>(old)) by close();
                            have separate(statement(0).statement(0).statement(1).statement(2).statement(0).statement(1).statement(0).footprint, memory(identity->__rb_parent_color)) by close();
                            have at(statement(0).statement(0).statement(1).statement(2).statement(0).statement(1).statement(0).exit, identity->__rb_parent_color)
                                == at(statement(0).statement(0).statement(1).statement(2).statement(0).statement(1).statement(0).entry, identity->__rb_parent_color) by {
                                preserve(memory(identity->__rb_parent_color), statement(0).statement(0).statement(1).statement(2).statement(0).statement(1).statement(0));
                            }
                            have ((identity->__rb_parent_color & ~3) as (struct rb_node *)) == grandparent by {
                                rewrite(identity->__rb_parent_color, at(statement(0).entry, identity->__rb_parent_color));
                                close();
                            }
                            let after = fold(ctx_at(new, root), {
                                model: Context::Right(identity, grandparent, color, sibling_model, outer_model),
                                sibling: sibling, up: outer
                            });
                            close();
                        } else {
                            step_until(function.exit);
                            have parent->rb_right == new by close();
                            have separate(statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).footprint, memory(old->__rb_parent_color)) by close();
                            have at(statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).exit, load<uint64 *>(old))
                                == at(statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).entry, load<uint64 *>(old)) by {
                                preserve(memory(old->__rb_parent_color), statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0));
                            }
                            have load<uint64 *>(old) == old(load<uint64 *>(old)) by close();
                            have separate(statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).footprint, memory(identity->__rb_parent_color)) by close();
                            have at(statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).exit, identity->__rb_parent_color)
                                == at(statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0).entry, identity->__rb_parent_color) by {
                                preserve(memory(identity->__rb_parent_color), statement(0).statement(0).statement(1).statement(2).statement(1).statement(1).statement(2).statement(1).statement(0));
                            }
                            have ((identity->__rb_parent_color & ~3) as (struct rb_node *)) == grandparent by {
                                rewrite(identity->__rb_parent_color, at(statement(0).entry, identity->__rb_parent_color));
                                close();
                            }
                            let after = fold(ctx_at(new, root), {
                                model: Context::Right(identity, grandparent, color, sibling_model, outer_model),
                                sibling: sibling, up: outer
                            });
                            close();
                        }
                    }
                },
            }
        },
    }
}
