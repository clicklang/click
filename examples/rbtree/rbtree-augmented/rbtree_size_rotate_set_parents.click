import click::separation;
verifying "rb_insert_augmented.c" as insert;
verifying "rbtree_size_compute.c";
verifying "rbtree_size_copy.c";
import "rbtree_size_link_distinct.click";

theorem sized_aligned_parent_word_from_bit(p: void*, bit: int32) {
    requires aligned(p, 8);
    requires 0 <= bit;
    requires bit <= 1;
    ensures (address(p) | bit) == address(p) + bit by {
        if bit == 0 { rewrite(bit, 0); close(); } else {
            have 1 <= bit by { deduce(0 <= bit, not(bit == 0)); }
            have bit == 1 by { deduce(1 <= bit, bit <= 1); }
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

theorem sized_word_matches_neither(word: uint64, first: uint64, second: uint64) {
    requires word != first;
    requires word != second;
    ensures (if word == first { 1 } else { if word == second { 1 } else { 0 } }) == 0 by {
        have (if word == first { 1 } else { (if word == second { 1 } else { 0 }) }) == (if word == second { 1 } else { 0 }) by {
            close();
        }
        rewrite((if word == first { 1 } else { (if word == second { 1 } else { 0 }) }), (if word == second { 1 } else { 0 }));
        have (if word == second { 1 } else { 0 }) == 0 by {
            close();
        }
        rewrite((if word == second { 1 } else { 0 }), 0);
        close();
    }
}

theorem sized_word_matches_second(word: uint64, first: uint64, second: uint64) {
    requires word == second;
    ensures (if word == first { 1 } else { if word == second { 1 } else { 0 } }) == 1 by {
        if word == first {
            have (if word == first { 1 } else { (if word == second { 1 } else { 0 }) }) == 1 by {
                close();
            }
            rewrite((if word == first { 1 } else { (if word == second { 1 } else { 0 }) }), 1);
            close();
        } else {
            have (if word == first { 1 } else { (if word == second { 1 } else { 0 }) }) == (if word == second { 1 } else { 0 }) by {
                close();
            }
            rewrite((if word == first { 1 } else { (if word == second { 1 } else { 0 }) }), (if word == second { 1 } else { 0 }));
            have (if word == second { 1 } else { 0 }) == 1 by {
                close();
            }
            rewrite((if word == second { 1 } else { 0 }), 1);
            close();
        }
    }
}

function sized_context_parent_word(ctx: SizedContext, word: uint64) -> int32 {
    match ctx {
        SizedContext::Top => if word == 0u64 { 1 } else { if word == 1u64 { 1 } else { 0 } },
        SizedContext::Left(node, parent, color, count, sibling, up) =>
            if word == address(node) { 1 } else { if word == address(node) + 1u64 { 1 } else { 0 } },
        SizedContext::Right(node, parent, color, count, sibling, up) =>
            if word == address(node) { 1 } else { if word == address(node) + 1u64 { 1 } else { 0 } },
    }
}

theorem sized_context_parent_word_black(ctx: SizedContext, parent: struct rb_node*, word: uint64) {
    requires parent == sized_context_parent(ctx, 0);
    requires word == address(parent) + 1;
    ensures sized_context_parent_word(ctx, word) == 1 by {
        match ctx {
            SizedContext::Top => {
                have parent == 0 by {
                    rewrite(parent, sized_context_parent(ctx, 0));
                    rewrite(ctx, SizedContext::Top);
                    reveal(sized_context_parent(SizedContext::Top, 0)); close();
                }
                have word == address(0) + 1 by {
                    rewrite(word, address(parent) + 1);
                    rewrite(parent, 0); close();
                }
                rewrite(ctx, SizedContext::Top);
                reveal(sized_context_parent_word(SizedContext::Top, word));
                have word == 1u64 by { rewrite(word, address(0) + 1); close(); }
                apply(sized_word_matches_second(word, 0u64, 1u64));
                close();
            },
            SizedContext::Left(a, ancestor, color, count, sibling, up) => {
                have parent == a by {
                    rewrite(parent, sized_context_parent(ctx, 0));
                    rewrite(ctx, SizedContext::Left(a, ancestor, color, count, sibling, up));
                    reveal(sized_context_parent(SizedContext::Left(a, ancestor, color, count, sibling, up), 0)); close();
                }
                have word == address(a) + 1 by {
                    rewrite(a, parent); close();
                }
                rewrite(ctx, SizedContext::Left(a, ancestor, color, count, sibling, up));
                reveal(sized_context_parent_word(SizedContext::Left(a, ancestor, color, count, sibling, up), word));
                apply(sized_word_matches_second(word, address(a), address(a) + 1u64));
                close();
            },
            SizedContext::Right(a, ancestor, color, count, sibling, up) => {
                have parent == a by {
                    rewrite(parent, sized_context_parent(ctx, 0));
                    rewrite(ctx, SizedContext::Right(a, ancestor, color, count, sibling, up));
                    reveal(sized_context_parent(SizedContext::Right(a, ancestor, color, count, sibling, up), 0)); close();
                }
                have word == address(a) + 1 by {
                    rewrite(a, parent); close();
                }
                rewrite(ctx, SizedContext::Right(a, ancestor, color, count, sibling, up));
                reveal(sized_context_parent_word(SizedContext::Right(a, ancestor, color, count, sibling, up), word));
                apply(sized_word_matches_second(word, address(a), address(a) + 1u64));
                close();
            },
        }
    }
}

// Keep the complete copied parent pointer across the ancestor-link update.
resource sized_copied_parent_tag(p: struct rb_node*, up: struct rb_node*) {
    field word: uint64;
    owns p->__rb_parent_color;
    fact p->__rb_parent_color == word;
    fact ((p->__rb_parent_color & ~3) as (struct rb_node*)) == up;
}

void insert::__rb_rotate_set_parents(struct rb_node* old, struct rb_node* new,
                             struct rb_root* root, int32 color) {
    consumes c: sized_link_at(old, root, (old as (uint8 *) as (struct sized_node *))->size);
    owns old->__rb_parent_color;
    owns (old as (uint8 *) as (struct sized_node *))->size;
    owns new->__rb_parent_color;
    requires old != 0;
    requires new != 0;
    requires aligned(new, 8);
    requires 0 <= color;
    requires color <= 1;
    requires sized_context_parent_word(c.model, old->__rb_parent_color) == 1;
    // The numeric word relation does not establish the parent provenance.
    requires ((old->__rb_parent_color & ~3) as (struct rb_node *))
        == sized_context_parent(c.model, 0);
    produces after: sized_link_at(new, root, old((old as (uint8 *) as (struct sized_node *))->size));
    ensures after.model == old(c.model);
    ensures (old as (uint8 *) as (struct sized_node *))->size == old((old as (uint8 *) as (struct sized_node *))->size);
    ensures new->__rb_parent_color == old(old->__rb_parent_color);
    ensures ((new->__rb_parent_color & ~3) as (struct rb_node *))
        == sized_context_parent(old(c.model), 0);
    ensures old->__rb_parent_color == address(new) + color;
    ensures ((old->__rb_parent_color & ~3) as (struct rb_node *)) == new;
} by {
    sized_link_replacement_distinct(old, new, root,
        (old as (uint8 *) as (struct sized_node *))->size, { link: c });
    have sized_context_parent(old(c.model), 0) == 0 or new != sized_context_parent(old(c.model), 0) by {
        rewrite(old(c.model), c.model); close();
    }
    match c.model {
        SizedContext::Top => {
            let { frames: frames } = unfold(c);
            unfold(frames);
            let frames = fold(sized_context_at(old, root->rb_node, 0, (old as (uint8 *) as (struct sized_node *))->size), { model: SizedContext::Top });
            let d = fold(sized_link_at(old, root, (old as (uint8 *) as (struct sized_node *))->size), { model: SizedContext::Top, frames: frames });
            have sized_context_parent_word(d.model, old->__rb_parent_color) == 1 by { rewrite(d.model, SizedContext::Top); rewrite(SizedContext::Top, old(c.model)); close(); }
            have (old->__rb_parent_color & ~3) == 0 by {
                if old->__rb_parent_color == 0 {
                    rewrite(old->__rb_parent_color, 0); close();
                } else {
                    have old->__rb_parent_color == 1 by {
                        if old->__rb_parent_color == 1 { close(); } else {
                            have sized_context_parent_word(d.model, old->__rb_parent_color) == 0 by {
                                rewrite(d.model, SizedContext::Top); reveal(sized_context_parent_word(SizedContext::Top, old->__rb_parent_color));
                                apply(sized_word_matches_neither(old->__rb_parent_color, 0u64, 1u64));
                                close();
                            }
                            have not(sized_context_parent_word(d.model, old->__rb_parent_color) == 1) by { rewrite(sized_context_parent_word(d.model, old->__rb_parent_color), 0); close(); }
                            close();
                        }
                    }
                    rewrite(old->__rb_parent_color, 1); close();
                }
            }
            let s0 = statement(0).entry; step();
            have (old as (uint8 *) as (struct sized_node *))->size == at(s0, (old as (uint8 *) as (struct sized_node *))->size) by close();
            let s1 = statement(0).region(1).entry; step();
            have (old as (uint8 *) as (struct sized_node *))->size == at(s1, (old as (uint8 *) as (struct sized_node *))->size) by close();
            step(); // Assign the decoded parent before reading the C local.
            have parent == 0;
            have parent == sized_context_parent(d.model, 0) by { rewrite(d.model, SizedContext::Top); reveal(sized_context_parent(SizedContext::Top, 0)); close(); }
            let s2 = statement(1).entry; step();
            have separate(memory((&((old as (uint8 *) as (struct sized_node *))->size))[0..1]), memory(new->__rb_parent_color)) by { close(); }
            have separate(statement(1).footprint, memory((&((old as (uint8 *) as (struct sized_node *))->size))[0..1])) by {
                close();
            }
            have (old as (uint8 *) as (struct sized_node *))->size == at(s2, (old as (uint8 *) as (struct sized_node *))->size) by {
                preserve(memory((&((old as (uint8 *) as (struct sized_node *))->size))[0..1]), statement(1));
            }
            let s3 = statement(2).entry; step();
            have (old as (uint8 *) as (struct sized_node *))->size == at(s3, (old as (uint8 *) as (struct sized_node *))->size) by close();
            have old->__rb_parent_color == (address(new) | color);
            have old->__rb_parent_color == address(new) + color by {
                rewrite(old->__rb_parent_color, (address(new) | color));
                apply(sized_aligned_parent_word_from_bit(new, color));
            }
            have parent == 0 or new != parent by {
                rewrite(parent, sized_context_parent(d.model, 0));
                rewrite(d.model, old(c.model)); close();
            }
            have separate(d, memory(new->__rb_parent_color)) by { close(); }
            have separate(memory(old->__rb_parent_color), memory(new->__rb_parent_color)) by { close(); }
            have separate(memory((old as (uint8 *) as (struct sized_node *))->size), memory(new->__rb_parent_color)) by { close(); }
            have separate(statement(2).footprint, memory(new->__rb_parent_color)) by {
                deduce(separate(memory(old->__rb_parent_color), memory(new->__rb_parent_color)));
            }
            have new->__rb_parent_color == at(s3, new->__rb_parent_color) by {
                preserve(memory(new->__rb_parent_color), statement(2));
            }
            have load<uint64 *>(new) == at(s3, load<uint64 *>(new)) by {
                preserve(memory(new->__rb_parent_color), statement(2));
            }
            let words = statement(2).exit;
            have at(words, new->__rb_parent_color) == old(old->__rb_parent_color) by close();
            have at(words, old->__rb_parent_color) == address(new) + color by close();
            have parent == sized_context_parent(old(c.model), 0) by close();
            have ((new->__rb_parent_color & ~3) as (struct rb_node*)) == parent by close();
            let copied_tag = fold(sized_copied_parent_tag(new, parent), { word: new->__rb_parent_color });
            let { after: after } = step(insert::__rb_change_child, { before: d });
            unfold(copied_tag);
            have old->__rb_parent_color == address(new) + color by {
                have old->__rb_parent_color == at(words, old->__rb_parent_color);
                rewrite(old->__rb_parent_color, at(words, old->__rb_parent_color)); close();
            }
            have new->__rb_parent_color == old(old->__rb_parent_color) by close();
            have ((new->__rb_parent_color & ~3) as (struct rb_node*)) == sized_context_parent(old(c.model), 0) by close();
            step_until(function.exit);
        },
        SizedContext::Left(id, above, pc, count, sibling, up) => {
            have ((old->__rb_parent_color & ~3) as (struct rb_node *)) == id by {
                rewrite(((old->__rb_parent_color & ~3) as (struct rb_node *)), sized_context_parent(c.model, 0));
                rewrite(c.model, SizedContext::Left(id, above, pc, count, sibling, up));
                reveal(sized_context_parent(SizedContext::Left(id, above, pc, count, sibling, up), 0));
                close();
            }
            let { frames: frames } = unfold(c);
            let { metadata: metadata, sibling: s, up: u } = unfold(frames);
            let frames = fold(sized_context_at(old, root->rb_node, 0, (old as (uint8 *) as (struct sized_node *))->size), { model: SizedContext::Left(id, above, pc, count, sibling, up), metadata: metadata, sibling: s, up: u });
            let d = fold(sized_link_at(old, root, (old as (uint8 *) as (struct sized_node *))->size), { model: SizedContext::Left(id, above, pc, count, sibling, up), frames: frames });
            have sized_context_parent_word(d.model, old->__rb_parent_color) == 1 by { rewrite(d.model, SizedContext::Left(id, above, pc, count, sibling, up)); rewrite(SizedContext::Left(id, above, pc, count, sibling, up), old(c.model)); close(); }
            have (old->__rb_parent_color & ~3) == address(id) by {
                if old->__rb_parent_color == address(id) {
                    deduce(old->__rb_parent_color == address(id), aligned(id, 8));
                } else {
                    have old->__rb_parent_color == address(id) + 1 by {
                        if old->__rb_parent_color == address(id) + 1 { close(); } else {
                            have sized_context_parent_word(d.model, old->__rb_parent_color) == 0 by {
                                rewrite(d.model, SizedContext::Left(id, above, pc, count, sibling, up));
                                reveal(sized_context_parent_word(SizedContext::Left(id, above, pc, count, sibling, up), old->__rb_parent_color));
                                rewrite(sized_context_parent_word(SizedContext::Left(id, above, pc, count, sibling, up), old->__rb_parent_color), if old->__rb_parent_color == address(id) { 1 } else { if old->__rb_parent_color == address(id) + 1u64 { 1 } else { 0 } });
                                apply(sized_word_matches_neither(old->__rb_parent_color, address(id), address(id) + 1u64));
                                close();
                            }
                            have not(sized_context_parent_word(d.model, old->__rb_parent_color) == 1) by { rewrite(sized_context_parent_word(d.model, old->__rb_parent_color), 0); close(); }
                            close();
                        }
                    }
                    deduce(old->__rb_parent_color == address(id) + 1, aligned(id, 8));
                }
            }
            let s0 = statement(0).entry; step();
            have (old as (uint8 *) as (struct sized_node *))->size == at(s0, (old as (uint8 *) as (struct sized_node *))->size) by close();
            let s1 = statement(0).region(1).entry; step();
            have (old as (uint8 *) as (struct sized_node *))->size == at(s1, (old as (uint8 *) as (struct sized_node *))->size) by close();
            step(); // Assign the decoded parent before reading the C local.
            have parent == id;
            have parent == sized_context_parent(d.model, 0) by { rewrite(d.model, SizedContext::Left(id, above, pc, count, sibling, up)); reveal(sized_context_parent(SizedContext::Left(id, above, pc, count, sibling, up), 0)); close(); }
            let s2 = statement(1).entry; step();
            have separate(memory((&((old as (uint8 *) as (struct sized_node *))->size))[0..1]), memory(new->__rb_parent_color)) by { close(); }
            have separate(statement(1).footprint, memory((&((old as (uint8 *) as (struct sized_node *))->size))[0..1])) by {
                close();
            }
            have (old as (uint8 *) as (struct sized_node *))->size == at(s2, (old as (uint8 *) as (struct sized_node *))->size) by {
                preserve(memory((&((old as (uint8 *) as (struct sized_node *))->size))[0..1]), statement(1));
            }
            let s3 = statement(2).entry; step();
            have (old as (uint8 *) as (struct sized_node *))->size == at(s3, (old as (uint8 *) as (struct sized_node *))->size) by close();
            have old->__rb_parent_color == (address(new) | color);
            have old->__rb_parent_color == address(new) + color by {
                rewrite(old->__rb_parent_color, (address(new) | color));
                apply(sized_aligned_parent_word_from_bit(new, color));
            }
            have parent == 0 or new != parent by {
                rewrite(parent, sized_context_parent(d.model, 0));
                rewrite(d.model, old(c.model)); close();
            }
            have separate(d, memory(new->__rb_parent_color)) by { close(); }
            have separate(memory(old->__rb_parent_color), memory(new->__rb_parent_color)) by { close(); }
            have separate(memory((old as (uint8 *) as (struct sized_node *))->size), memory(new->__rb_parent_color)) by { close(); }
            have separate(statement(2).footprint, memory(new->__rb_parent_color)) by {
                deduce(separate(memory(old->__rb_parent_color), memory(new->__rb_parent_color)));
            }
            have new->__rb_parent_color == at(s3, new->__rb_parent_color) by {
                preserve(memory(new->__rb_parent_color), statement(2));
            }
            have load<uint64 *>(new) == at(s3, load<uint64 *>(new)) by {
                preserve(memory(new->__rb_parent_color), statement(2));
            }
            let words = statement(2).exit;
            have at(words, new->__rb_parent_color) == old(old->__rb_parent_color) by close();
            have at(words, old->__rb_parent_color) == address(new) + color by close();
            have parent == sized_context_parent(old(c.model), 0) by close();
            have at(s3, ((new->__rb_parent_color & ~3) as (struct rb_node *))) == parent by close();
            have ((new->__rb_parent_color & ~3) as (struct rb_node *)) == at(s3, ((new->__rb_parent_color & ~3) as (struct rb_node *))) by close();
            have ((new->__rb_parent_color & ~3) as (struct rb_node*)) == parent by close();
            let copied_tag = fold(sized_copied_parent_tag(new, parent), { word: new->__rb_parent_color });
            let { after: after } = step(insert::__rb_change_child, { before: d });
            unfold(copied_tag);
            have old->__rb_parent_color == address(new) + color by {
                have old->__rb_parent_color == at(words, old->__rb_parent_color);
                rewrite(old->__rb_parent_color, at(words, old->__rb_parent_color)); close();
            }
            have new->__rb_parent_color == old(old->__rb_parent_color) by close();
            have ((new->__rb_parent_color & ~3) as (struct rb_node*)) == sized_context_parent(old(c.model), 0) by close();
            step_until(function.exit);
        },
        SizedContext::Right(id, above, pc, count, sibling, up) => {
            have ((old->__rb_parent_color & ~3) as (struct rb_node *)) == id by {
                rewrite(((old->__rb_parent_color & ~3) as (struct rb_node *)), sized_context_parent(c.model, 0));
                rewrite(c.model, SizedContext::Right(id, above, pc, count, sibling, up));
                reveal(sized_context_parent(SizedContext::Right(id, above, pc, count, sibling, up), 0));
                close();
            }
            let { frames: frames } = unfold(c);
            let { metadata: metadata, sibling: s, up: u } = unfold(frames);
            let frames = fold(sized_context_at(old, root->rb_node, 0, (old as (uint8 *) as (struct sized_node *))->size), { model: SizedContext::Right(id, above, pc, count, sibling, up), metadata: metadata, sibling: s, up: u });
            let d = fold(sized_link_at(old, root, (old as (uint8 *) as (struct sized_node *))->size), { model: SizedContext::Right(id, above, pc, count, sibling, up), frames: frames });
            have sized_context_parent_word(d.model, old->__rb_parent_color) == 1 by { rewrite(d.model, SizedContext::Right(id, above, pc, count, sibling, up)); rewrite(SizedContext::Right(id, above, pc, count, sibling, up), old(c.model)); close(); }
            have (old->__rb_parent_color & ~3) == address(id) by {
                if old->__rb_parent_color == address(id) {
                    deduce(old->__rb_parent_color == address(id), aligned(id, 8));
                } else {
                    have old->__rb_parent_color == address(id) + 1 by {
                        if old->__rb_parent_color == address(id) + 1 { close(); } else {
                            have sized_context_parent_word(d.model, old->__rb_parent_color) == 0 by {
                                rewrite(d.model, SizedContext::Right(id, above, pc, count, sibling, up));
                                reveal(sized_context_parent_word(SizedContext::Right(id, above, pc, count, sibling, up), old->__rb_parent_color));
                                rewrite(sized_context_parent_word(SizedContext::Right(id, above, pc, count, sibling, up), old->__rb_parent_color), if old->__rb_parent_color == address(id) { 1 } else { if old->__rb_parent_color == address(id) + 1u64 { 1 } else { 0 } });
                                apply(sized_word_matches_neither(old->__rb_parent_color, address(id), address(id) + 1u64));
                                close();
                            }
                            have not(sized_context_parent_word(d.model, old->__rb_parent_color) == 1) by { rewrite(sized_context_parent_word(d.model, old->__rb_parent_color), 0); close(); }
                            close();
                        }
                    }
                    deduce(old->__rb_parent_color == address(id) + 1, aligned(id, 8));
                }
            }
            let s0 = statement(0).entry; step();
            have (old as (uint8 *) as (struct sized_node *))->size == at(s0, (old as (uint8 *) as (struct sized_node *))->size) by close();
            let s1 = statement(0).region(1).entry; step();
            have (old as (uint8 *) as (struct sized_node *))->size == at(s1, (old as (uint8 *) as (struct sized_node *))->size) by close();
            step(); // Assign the decoded parent before reading the C local.
            have parent == id;
            have parent == sized_context_parent(d.model, 0) by { rewrite(d.model, SizedContext::Right(id, above, pc, count, sibling, up)); reveal(sized_context_parent(SizedContext::Right(id, above, pc, count, sibling, up), 0)); close(); }
            let s2 = statement(1).entry; step();
            have separate(memory((&((old as (uint8 *) as (struct sized_node *))->size))[0..1]), memory(new->__rb_parent_color)) by { close(); }
            have separate(statement(1).footprint, memory((&((old as (uint8 *) as (struct sized_node *))->size))[0..1])) by {
                close();
            }
            have (old as (uint8 *) as (struct sized_node *))->size == at(s2, (old as (uint8 *) as (struct sized_node *))->size) by {
                preserve(memory((&((old as (uint8 *) as (struct sized_node *))->size))[0..1]), statement(1));
            }
            let s3 = statement(2).entry; step();
            have (old as (uint8 *) as (struct sized_node *))->size == at(s3, (old as (uint8 *) as (struct sized_node *))->size) by close();
            have old->__rb_parent_color == (address(new) | color);
            have old->__rb_parent_color == address(new) + color by {
                rewrite(old->__rb_parent_color, (address(new) | color));
                apply(sized_aligned_parent_word_from_bit(new, color));
            }
            have parent == 0 or new != parent by {
                rewrite(parent, sized_context_parent(d.model, 0));
                rewrite(d.model, old(c.model)); close();
            }
            have separate(d, memory(new->__rb_parent_color)) by { close(); }
            have separate(memory(old->__rb_parent_color), memory(new->__rb_parent_color)) by { close(); }
            have separate(memory((old as (uint8 *) as (struct sized_node *))->size), memory(new->__rb_parent_color)) by { close(); }
            have separate(statement(2).footprint, memory(new->__rb_parent_color)) by {
                deduce(separate(memory(old->__rb_parent_color), memory(new->__rb_parent_color)));
            }
            have new->__rb_parent_color == at(s3, new->__rb_parent_color) by {
                preserve(memory(new->__rb_parent_color), statement(2));
            }
            have load<uint64 *>(new) == at(s3, load<uint64 *>(new)) by {
                preserve(memory(new->__rb_parent_color), statement(2));
            }
            let words = statement(2).exit;
            have at(words, new->__rb_parent_color) == old(old->__rb_parent_color) by close();
            have at(words, old->__rb_parent_color) == address(new) + color by close();
            have parent == sized_context_parent(old(c.model), 0) by close();
            have at(s3, ((new->__rb_parent_color & ~3) as (struct rb_node *))) == parent by close();
            have ((new->__rb_parent_color & ~3) as (struct rb_node *)) == at(s3, ((new->__rb_parent_color & ~3) as (struct rb_node *))) by close();
            have ((new->__rb_parent_color & ~3) as (struct rb_node*)) == parent by close();
            let copied_tag = fold(sized_copied_parent_tag(new, parent), { word: new->__rb_parent_color });
            let { after: after } = step(insert::__rb_change_child, { before: d });
            unfold(copied_tag);
            have old->__rb_parent_color == address(new) + color by {
                have old->__rb_parent_color == at(words, old->__rb_parent_color);
                rewrite(old->__rb_parent_color, at(words, old->__rb_parent_color)); close();
            }
            have new->__rb_parent_color == old(old->__rb_parent_color) by close();
            have ((new->__rb_parent_color & ~3) as (struct rb_node*)) == sized_context_parent(old(c.model), 0) by close();
            step_until(function.exit);
        },
    }
}
