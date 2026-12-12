verifying "inputs/lib/rbtree.c";
import "rbtree_model.click";
import click::integer;

spec enum InsertParent { To(struct rb_node*), }

resource insert_red_tag(p: struct rb_node*) {
    field link: InsertParent;
    match link {
        InsertParent::To(parent) => {
            owns p->__rb_parent_color;
            fact aligned(parent, 8);
            fact p->__rb_parent_color == address(parent) + (p->__rb_parent_color & 1);
            fact ((p->__rb_parent_color & ~3) as (struct rb_node*)) == parent;
            fact (p->__rb_parent_color & 1) == 0;
        },
    }
}

struct rb_node* rb_red_parent(struct rb_node* red) {
    consumes before: insert_red_tag(red);
    produces after: insert_red_tag(red);
    ensures after.link == old(before.link);
    ensures result == old((red->__rb_parent_color & ~3) as (struct rb_node*));
    ensures InsertParent::To(result) == old(before.link);
} by {
    match before.link {
        InsertParent::To(up) => {
            unfold(before);
            have red->__rb_parent_color == address(up) by {
                rewrite(red->__rb_parent_color, address(up) + (red->__rb_parent_color & 1));
                rewrite((red->__rb_parent_color & 1), 0);
                close();
            }
            step_until(function.exit);
            let after = fold(insert_red_tag(red), { link: InsertParent::To(up) });
            have result == up by close();
        },
    }
}

resource insert_saved_tag(p: struct rb_node*, up: struct rb_node*) {
    field word: uint64;
    owns p->__rb_parent_color;
    fact p->__rb_parent_color == word;
    fact ((p->__rb_parent_color & ~3) as (struct rb_node*)) == up;
}

resource insert_saved_parent_word(p: struct rb_node*, up: struct rb_node*) {
    field word: uint64;
    owns p->__rb_parent_color;
    fact p->__rb_parent_color == word;
    fact ((p->__rb_parent_color & ~3) as (struct rb_node*)) == up;
}

theorem aligned_parent_word_from_bit(p: void*, bit: int32) {
    requires aligned(p, 8);
    requires 0 <= bit;
    requires bit <= 1;
    ensures (address(p) | bit) == address(p) + bit by {
        if bit == 0 {
            rewrite(bit, 0);
            close();
        } else {
            have 1 <= bit by deduce(0 <= bit, not(bit == 0));
            have bit == 1 by deduce(1 <= bit, bit <= 1);
            rewrite(bit, 1);
            have (address(p) & 7u64) == 0u64 by close();
            apply(click::integer::uint64_mask_subset(address(p), 7u64, 1u64));
            apply(click::integer::uint64_or_disjoint(address(p), 1u64));
            have (address(p) | 1u64) == ((address(p) + 1u64) as uint64) by close();
            have (address(p) | bit) == (address(p) | 1u64) by close();
            have (address(p) + bit) == ((address(p) + 1u64) as uint64) by close();
        }
    }
}

void rb_set_parent_color(struct rb_node* rb, struct rb_node* p, int32 color) {
    owns rb->__rb_parent_color;
    requires 0 <= color;
    requires color <= 1;
    requires aligned(p, 8);
    ensures rb->__rb_parent_color == (address(p) | color);
    ensures rb->__rb_parent_color == address(p) + color;
    ensures (rb->__rb_parent_color & 1) == color;
    ensures rb->__rb_parent_color == address(p) + (rb->__rb_parent_color & 1);
    ensures ((rb->__rb_parent_color & ~3) as (struct rb_node *)) == p;
} by {
    have aligned(p, 2) by deduce(aligned(p, 8));
    have aligned(p, 4) by deduce(aligned(p, 8));
    step();
    have rb->__rb_parent_color == address(p) + color by close();
    apply(aligned_parent_word_from_bit(p, color));
    have rb->__rb_parent_color == (address(p) | color) by {
        rewrite((address(p) | color), address(p) + color);
        close();
    }
    have ((rb->__rb_parent_color & ~3) as (struct rb_node *)) == p by close();
    have (rb->__rb_parent_color & 1) == color by {
        if color == 0 {
            rewrite(color, 0);
            close();
        } else {
            have color == 1 by deduce(0 <= color, color <= 1, not(color == 0));
            rewrite(color, 1);
            close();
        }
    }
    have rb->__rb_parent_color == address(p) + (rb->__rb_parent_color & 1) by close();
    step();
}

void __rb_change_child(struct rb_node* old, struct rb_node* new,
                       struct rb_node* parent, struct rb_root* root) {
    consumes before: ctx_at(old, root);
    owns saved: insert_saved_tag(old, new);
    requires old != 0;
    requires ctx_node_is(before.model, parent) == 1;
    produces after: ctx_at(new, root);
    ensures after.model == old(before.model);
    ensures saved.word == old(saved.word);
} by {
    match before.model {
        Context::Top => {
            have parent == 0 by {
                apply(ctx_node_is_identity(Context::Top, parent));
                reveal(ctx_identity(Context::Top));
                rewrite(parent, ctx_identity(Context::Top));
                close();
            }
            unfold(before);
            step_until(function.exit);
            let after = fold(ctx_at(new, root), { model: Context::Top });
            close();
        },
        Context::Left(identity, grandparent, color, sibling_model, outer_model) => {
            have parent == identity by {
                apply(ctx_node_is_identity(Context::Left(identity, grandparent, color, sibling_model, outer_model), parent));
                reveal(ctx_identity(Context::Left(identity, grandparent, color, sibling_model, outer_model)));
                rewrite(parent, ctx_identity(Context::Left(identity, grandparent, color, sibling_model, outer_model)));
                close();
            }
            let { sibling: sibling, up: outer } = unfold(before);
            have separate(memory(parent->rb_left), memory(identity->__rb_parent_color)) by {
                rewrite(parent, identity);
                close();
            }
            have separate(memory(parent->rb_left), memory(identity->rb_right)) by {
                rewrite(parent, identity);
                close();
            }
            let before_write = statement(0).statement(0).statement(0).entry;
            step_until(function.exit);
            have separate(statement(0).statement(0).statement(0).footprint, memory(identity->__rb_parent_color)) by close();
            have identity->__rb_parent_color == at(before_write, identity->__rb_parent_color) by {
                preserve(memory(identity->__rb_parent_color), statement(0).statement(0).statement(0));
            }
            have identity->__rb_parent_color == address(grandparent) + (identity->__rb_parent_color & 1) by {
                rewrite(identity->__rb_parent_color, at(before_write, identity->__rb_parent_color));
                close();
            }
            have ((identity->__rb_parent_color & ~3) as (struct rb_node *)) == grandparent by {
                rewrite(identity->__rb_parent_color, at(before_write, identity->__rb_parent_color));
                close();
            }
            have separate(statement(0).statement(0).statement(0).footprint, memory(identity->rb_right)) by close();
            have identity->rb_right == at(before_write, identity->rb_right) by {
                preserve(memory(identity->rb_right), statement(0).statement(0).statement(0));
            }
            let after = fold(ctx_at(new, root), {
                model: Context::Left(identity, grandparent, color, sibling_model, outer_model),
                up: outer,
                sibling: sibling
            });
            close();
        },
        Context::Right(identity, grandparent, color, sibling_model, outer_model) => {
            have parent == identity by {
                apply(ctx_node_is_identity(Context::Right(identity, grandparent, color, sibling_model, outer_model), parent));
                reveal(ctx_identity(Context::Right(identity, grandparent, color, sibling_model, outer_model)));
                rewrite(parent, ctx_identity(Context::Right(identity, grandparent, color, sibling_model, outer_model)));
                close();
            }
            let { sibling: sibling, up: outer } = unfold(before);
            match sibling.model {
                RbTree::Empty => {
                    unfold(sibling);
                    let sibling = fold(rb_at(0), { model: RbTree::Empty });
                    have separate(memory(parent->rb_right), memory(identity->__rb_parent_color)) by {
                        rewrite(parent, identity);
                        close();
                    }
                    have separate(memory(parent->rb_right), memory(identity->rb_left)) by {
                        rewrite(parent, identity);
                        close();
                    }
                    let before_write = statement(0).statement(0).statement(1).entry;
                    step_until(function.exit);
                    have separate(statement(0).statement(0).statement(1).footprint, memory(identity->__rb_parent_color)) by close();
                    have identity->__rb_parent_color == at(before_write, identity->__rb_parent_color) by {
                        preserve(memory(identity->__rb_parent_color), statement(0).statement(0).statement(1));
                    }
                    have identity->__rb_parent_color == address(grandparent) + (identity->__rb_parent_color & 1) by {
                        rewrite(identity->__rb_parent_color, at(before_write, identity->__rb_parent_color));
                        close();
                    }
                    have ((identity->__rb_parent_color & ~3) as (struct rb_node *)) == grandparent by {
                        rewrite(identity->__rb_parent_color, at(before_write, identity->__rb_parent_color));
                        close();
                    }
                    have separate(statement(0).statement(0).statement(1).footprint, memory(identity->rb_left)) by close();
                    have identity->rb_left == at(before_write, identity->rb_left) by {
                        preserve(memory(identity->rb_left), statement(0).statement(0).statement(1));
                    }
                    let after = fold(ctx_at(new, root), {
                        model: Context::Right(identity, grandparent, color, sibling_model, outer_model),
                        up: outer,
                        sibling: sibling
                    });
                    close();
                },
                RbTree::Node(sid, sp, sc, sl, sr) => {
                    unfold(saved);
                    let { left: left, right: right } = unfold(sibling);
                    have separate(memory(sid->__rb_parent_color), memory(old->__rb_parent_color)) by close();
                    have sid != old by close();
                    let saved = fold(insert_saved_tag(old, new), { word: old->__rb_parent_color });
                    let sibling = fold(rb_at(sid), {
                        model: RbTree::Node(sid, sp, sc, sl, sr),
                        left: left, right: right
                    });
                    have separate(memory(parent->rb_right), memory(identity->__rb_parent_color)) by {
                        rewrite(parent, identity);
                        close();
                    }
                    have separate(memory(parent->rb_right), memory(identity->rb_left)) by {
                        rewrite(parent, identity);
                        close();
                    }
                    let before_write = statement(0).statement(0).statement(1).entry;
                    step_until(function.exit);
                    have separate(statement(0).statement(0).statement(1).footprint, memory(identity->__rb_parent_color)) by close();
                    have identity->__rb_parent_color == at(before_write, identity->__rb_parent_color) by {
                        preserve(memory(identity->__rb_parent_color), statement(0).statement(0).statement(1));
                    }
                    have identity->__rb_parent_color == address(grandparent) + (identity->__rb_parent_color & 1) by {
                        rewrite(identity->__rb_parent_color, at(before_write, identity->__rb_parent_color));
                        close();
                    }
                    have ((identity->__rb_parent_color & ~3) as (struct rb_node *)) == grandparent by {
                        rewrite(identity->__rb_parent_color, at(before_write, identity->__rb_parent_color));
                        close();
                    }
                    have separate(statement(0).statement(0).statement(1).footprint, memory(identity->rb_left)) by close();
                    have identity->rb_left == at(before_write, identity->rb_left) by {
                        preserve(memory(identity->rb_left), statement(0).statement(0).statement(1));
                    }
                    let after = fold(ctx_at(new, root), {
                        model: Context::Right(identity, grandparent, color, sibling_model, outer_model),
                        up: outer,
                        sibling: sibling
                    });
                    close();
                },
            }
        },
    }
}

function ctx_parent_word(ctx: Context, word: uint64) -> int32 {
    match ctx {
        Context::Top => if word == 0 { 1 } else { if word == 1 { 1 } else { 0 } },
        Context::Left(id, above, pc, sibling, up) => if word == address(id) { 1 } else { if word == address(id) + 1 { 1 } else { 0 } },
        Context::Right(id, above, pc, sibling, up) => if word == address(id) { 1 } else { if word == address(id) + 1 { 1 } else { 0 } },
    }
}

theorem insert_black_context_word(ctx: Context, p: struct rb_node*) {
    requires ctx_node_is(ctx, p) == 1;
    ensures ctx_parent_word(ctx, address(p) + 1) == 1 by {
        let ih = induct(ctx);
        match ctx {
            Context::Top => {
                reveal(ctx_parent_word(Context::Top, address(p) + 1));
                rewrite(ctx_parent_word(Context::Top, address(p) + 1), ((if ((address(p) + 1) as uint64) == 0 { 1 } else { (if ((address(p) + 1) as uint64) == 1 { 1 } else { 0 }) }) as int32));
                have p == 0 by {
                    apply(ctx_node_is_identity(Context::Top, p));
                    reveal(ctx_identity(Context::Top));
                    rewrite(p, ctx_identity(Context::Top));
                    close();
                }
                rewrite(p, 0);
                close();
            },
            Context::Left(id, up, shade, sibling, outer) => {
                have p == id by {
                    apply(ctx_node_is_identity(Context::Left(id, up, shade, sibling, outer), p));
                    reveal(ctx_identity(Context::Left(id, up, shade, sibling, outer)));
                    rewrite(p, ctx_identity(Context::Left(id, up, shade, sibling, outer)));
                    close();
                }
                rewrite(p, id);
                reveal(ctx_parent_word(Context::Left(id, up, shade, sibling, outer), address(id) + 1));
                rewrite(ctx_parent_word(Context::Left(id, up, shade, sibling, outer), address(id) + 1), ((if ((address(id) + 1) as uint64) == address(id) { 1 } else { (if ((address(id) + 1) as uint64) == (address(id) + 1) { 1 } else { 0 }) }) as int32));
                close();
            },
            Context::Right(id, up, shade, sibling, outer) => {
                have p == id by {
                    apply(ctx_node_is_identity(Context::Right(id, up, shade, sibling, outer), p));
                    reveal(ctx_identity(Context::Right(id, up, shade, sibling, outer)));
                    rewrite(p, ctx_identity(Context::Right(id, up, shade, sibling, outer)));
                    close();
                }
                rewrite(p, id);
                reveal(ctx_parent_word(Context::Right(id, up, shade, sibling, outer), address(id) + 1));
                rewrite(ctx_parent_word(Context::Right(id, up, shade, sibling, outer), address(id) + 1), ((if ((address(id) + 1) as uint64) == address(id) { 1 } else { (if ((address(id) + 1) as uint64) == (address(id) + 1) { 1 } else { 0 }) }) as int32));
                close();
            },
        }
    }
}

theorem insert_ctx_node_is_self(ctx: Context) {
    ensures ctx_node_is(ctx, ctx_identity(ctx)) == 1 by {
        match ctx {
            Context::Top => {
                rewrite(ctx, Context::Top);
                reveal(ctx_identity(Context::Top));
                reveal(ctx_node_is(Context::Top, ctx_identity(Context::Top)));
                close();
            },
            Context::Left(id, gp, col, sib, up) => {
                rewrite(ctx, Context::Left(id, gp, col, sib, up));
                reveal(ctx_identity(Context::Left(id, gp, col, sib, up)));
                reveal(ctx_node_is(Context::Left(id, gp, col, sib, up), ctx_identity(Context::Left(id, gp, col, sib, up))));
                close();
            },
            Context::Right(id, gp, col, sib, up) => {
                rewrite(ctx, Context::Right(id, gp, col, sib, up));
                reveal(ctx_identity(Context::Right(id, gp, col, sib, up)));
                reveal(ctx_node_is(Context::Right(id, gp, col, sib, up), ctx_identity(Context::Right(id, gp, col, sib, up))));
                close();
            },
        }
    }
}

void __rb_rotate_set_parents(struct rb_node* old, struct rb_node* new,
                             struct rb_root* root, int32 color) {
    consumes c: ctx_at(old, root);
    owns old->__rb_parent_color;
    owns new->__rb_parent_color;
    requires old != 0;
    requires new != 0;
    requires aligned(new, 8);
    requires 0 <= color;
    requires color <= 1;
    requires ctx_parent_word(c.model, old->__rb_parent_color) == 1;
    requires ((old->__rb_parent_color & ~3) as (struct rb_node *)) == ctx_identity(c.model);
    produces after: ctx_at(new, root);
    ensures after.model == old(c.model);
    ensures new->__rb_parent_color == old(old->__rb_parent_color);
    ensures old->__rb_parent_color == address(new) + color;
    ensures ((new->__rb_parent_color & ~3) as (struct rb_node *)) == ctx_identity(old(c.model));
    ensures ((old->__rb_parent_color & ~3) as (struct rb_node *)) == new;
} by {
    apply(insert_ctx_node_is_self(c.model));
    step();
    step();
    have parent == ctx_identity(old(c.model)) by close();
    have separate(memory(old->__rb_parent_color), memory(new->__rb_parent_color)) by close();
    step();
    have new->__rb_parent_color == old(old->__rb_parent_color) by close();
    have ((new->__rb_parent_color & ~3) as (struct rb_node *)) == ctx_identity(old(c.model)) by close();
    let saved_new = fold(insert_saved_parent_word(new, parent), { word: old(old->__rb_parent_color) });
    step();
    let saved_old = fold(insert_saved_tag(old, new), { word: old->__rb_parent_color });
    let { after: after } = step(__rb_change_child, { before: c, saved: saved_old });
    unfold(saved_old);
    unfold(saved_new);
    step_until(function.exit);
    close();
}
