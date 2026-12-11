verifying "inputs/lib/rbtree.c";
import "rbtree_helpers.click";

function ctx_identity(ctx: Context) -> struct rb_node* {
    match ctx {
        Context::Top => 0,
        Context::Left(identity, grandparent, color, sibling_model, up_model) => identity,
        Context::Right(identity, grandparent, color, sibling_model, up_model) => identity,
    }
}

resource saved_parent_word(n: struct rb_node*, parent: struct rb_node*) {
    field word: uint64;
    owns n->__rb_parent_color;
    fact n->__rb_parent_color == word;
    fact ((n->__rb_parent_color & ~3) as (struct rb_node *)) == parent;
}

theorem ctx_node_is_self(ctx: Context) {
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
    requires ((old->__rb_parent_color & ~3) as (struct rb_node *)) == ctx_identity(c.model);
    produces after_c: ctx_at(new, root);
    ensures after_c.model == old(c.model);
    ensures new->__rb_parent_color == old(old->__rb_parent_color);
    ensures ((new->__rb_parent_color & ~3) as (struct rb_node *)) == ctx_identity(old(c.model));
    ensures old->__rb_parent_color == address(new) + color;
    ensures ((old->__rb_parent_color & ~3) as (struct rb_node *)) == new;
    ensures (old->__rb_parent_color & 1) == color;
} by {
    apply(ctx_node_is_self(c.model));
    step();
    step();
    have parent == ctx_identity(old(c.model)) by close();
    have separate(memory(old->__rb_parent_color), memory(new->__rb_parent_color)) by close();
    step();
    have new->__rb_parent_color == old(old->__rb_parent_color) by close();
    have ((new->__rb_parent_color & ~3) as (struct rb_node *)) == ctx_identity(old(c.model)) by close();
    let saved = fold(saved_parent_word(new, parent), { word: old(old->__rb_parent_color) });
    step();
    let { after: after_c } = step(__rb_change_child, { before: c });
    unfold(saved);
    step_until(function.exit);
    close();
}
