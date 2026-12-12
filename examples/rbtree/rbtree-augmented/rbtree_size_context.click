// Ancestor frames retain cached sizes and untouched sibling subtrees.
verifying "rbtree_size_compute.c";
verifying "rbtree_size_copy.c";
import "rbtree_size_model.click";

spec enum SizedContext {
    Top,
    Left(struct rb_node*, struct rb_node*, Color, int32, SizedTree, SizedContext),
    Right(struct rb_node*, struct rb_node*, Color, int32, SizedTree, SizedContext),
}

function sized_context_shape(ctx: SizedContext) -> Context
    decreases ctx
{
    match ctx {
        SizedContext::Top => Context::Top,
        SizedContext::Left(node, parent, color, value, sibling, up) =>
            Context::Left(node, parent, color, sized_shape(sibling), sized_context_shape(up)),
        SizedContext::Right(node, parent, color, value, sibling, up) =>
            Context::Right(node, parent, color, sized_shape(sibling), sized_context_shape(up)),
    }
}

function sized_plug(ctx: SizedContext, sub: SizedTree) -> SizedTree
    decreases ctx
{
    match ctx {
        SizedContext::Top => sub,
        SizedContext::Left(node, parent, color, value, sibling, up) =>
            sized_plug(up, SizedTree::Node(node, parent, color, value, sub, sibling)),
        SizedContext::Right(node, parent, color, value, sibling, up) =>
            sized_plug(up, SizedTree::Node(node, parent, color, value, sibling, sub)),
    }
}

function sized_context_depth(ctx: SizedContext) -> Integer
    decreases ctx
{
    match ctx {
        SizedContext::Top => 0,
        SizedContext::Left(node, parent, color, value, sibling, up) => sized_context_depth(up) + 1,
        SizedContext::Right(node, parent, color, value, sibling, up) => sized_context_depth(up) + 1,
    }
}

// Remaining ancestors are coherent with the previously cached hole size.
function sized_context_valid(ctx: SizedContext, hole: Integer) -> int32
    decreases ctx
{
    match ctx {
        SizedContext::Top => 1,
        SizedContext::Left(node, parent, color, value, sibling, up) =>
            if to_integer(value) == 1 + hole + to_integer(sized_value(sibling))
            {
                if sized_counts_valid(sibling) == 1 {
                    if sized_context_valid(up, to_integer(value)) == 1 { 1 } else { 0 }
                } else { 0 }
            } else { 0 },
        SizedContext::Right(node, parent, color, value, sibling, up) =>
            if to_integer(value) == 1 + to_integer(sized_value(sibling)) + hole
            {
                if sized_counts_valid(sibling) == 1 {
                    if sized_context_valid(up, to_integer(value)) == 1 { 1 } else { 0 }
                } else { 0 }
            } else { 0 },
    }
}

theorem sized_plug_preserves_shape(ctx: SizedContext, sub: SizedTree) {
    ensures sized_shape(sized_plug(ctx, sub)) == plug(sized_context_shape(ctx), sized_shape(sub)) by {
        let ih = induct(ctx);
        match ctx {
            SizedContext::Top => {
                reveal(sized_plug(SizedContext::Top, sub));
                rewrite(sized_plug(SizedContext::Top(), sub), sub);
                reveal(sized_context_shape(SizedContext::Top));
                rewrite(sized_context_shape(SizedContext::Top()), Context::Top());
                reveal(plug(Context::Top, sized_shape(sub)));
                rewrite(plug(Context::Top(), sized_shape(sub)), sized_shape(sub));
                close();
            },
            SizedContext::Left(node, parent, color, value, sibling, up) => {
                apply(ih(up, SizedTree::Node(node, parent, color, value, sub, sibling)));
                reveal(sized_plug(SizedContext::Left(node, parent, color, value, sibling, up), sub));
                rewrite(sized_plug(SizedContext::Left(node, parent, color, value, sibling, up), sub), sized_plug(up, SizedTree::Node(node, parent, color, value, sub, sibling)));
                reveal(sized_context_shape(SizedContext::Left(node, parent, color, value, sibling, up)));
                rewrite(sized_context_shape(SizedContext::Left(node, parent, color, value, sibling, up)), Context::Left(node, parent, color, sized_shape(sibling), sized_context_shape(up)));
                reveal(plug(Context::Left(node, parent, color, sized_shape(sibling), sized_context_shape(up)), sized_shape(sub)));
                rewrite(plug(Context::Left(node, parent, color, sized_shape(sibling), sized_context_shape(up)), sized_shape(sub)), plug(sized_context_shape(up), RbTree::Node(node, parent, color, sized_shape(sub), sized_shape(sibling))));
                reveal(sized_shape(SizedTree::Node(node, parent, color, value, sub, sibling)));
                close();
            },
            SizedContext::Right(node, parent, color, value, sibling, up) => {
                apply(ih(up, SizedTree::Node(node, parent, color, value, sibling, sub)));
                reveal(sized_plug(SizedContext::Right(node, parent, color, value, sibling, up), sub));
                rewrite(sized_plug(SizedContext::Right(node, parent, color, value, sibling, up), sub), sized_plug(up, SizedTree::Node(node, parent, color, value, sibling, sub)));
                reveal(sized_context_shape(SizedContext::Right(node, parent, color, value, sibling, up)));
                rewrite(sized_context_shape(SizedContext::Right(node, parent, color, value, sibling, up)), Context::Right(node, parent, color, sized_shape(sibling), sized_context_shape(up)));
                reveal(plug(Context::Right(node, parent, color, sized_shape(sibling), sized_context_shape(up)), sized_shape(sub)));
                rewrite(plug(Context::Right(node, parent, color, sized_shape(sibling), sized_context_shape(up)), sized_shape(sub)), plug(sized_context_shape(up), RbTree::Node(node, parent, color, sized_shape(sibling), sized_shape(sub))));
                reveal(sized_shape(SizedTree::Node(node, parent, color, value, sibling, sub)));
                close();
            },
        }
    }
}

theorem sized_context_depth_nonnegative(ctx: SizedContext) {
    ensures 0 <= sized_context_depth(ctx) by {
        let ih = induct(ctx);
        match ctx {
            SizedContext::Top => { reveal(sized_context_depth(SizedContext::Top)); rewrite(sized_context_depth(SizedContext::Top()), (0 : Integer)); close(); },
            SizedContext::Left(node, parent, color, value, sibling, up) => {
                apply(ih(up));
                reveal(sized_context_depth(SizedContext::Left(node, parent, color, value, sibling, up)));
                rewrite(sized_context_depth(SizedContext::Left(node, parent, color, value, sibling, up)), ((sized_context_depth(up) + 1) : Integer));
                deduce(0 <= sized_context_depth(up));
            },
            SizedContext::Right(node, parent, color, value, sibling, up) => {
                apply(ih(up));
                reveal(sized_context_depth(SizedContext::Right(node, parent, color, value, sibling, up)));
                rewrite(sized_context_depth(SizedContext::Right(node, parent, color, value, sibling, up)), ((sized_context_depth(up) + 1) : Integer));
                deduce(0 <= sized_context_depth(up));
            },
        }
    }
}

// A context can be valid only if each of its three checks passes.
theorem sized_context_valid_checks(cached: Integer, expected: Integer, sibling: int32, ancestors: int32) {
    let above: int32 = if ancestors == 1 { 1 } else { 0 };
    let rest: int32 = if sibling == 1 { above } else { 0 };
    let valid: int32 = if cached == expected { rest } else { 0 };
    requires valid == 1;
    ensures cached == expected and sibling == 1 and ancestors == 1 by {
        have valid == 1 by {
            rewrite(valid, if cached == expected { rest } else { 0 });
            rewrite(rest, if sibling == 1 { above } else { 0 });
            rewrite(above, if ancestors == 1 { 1 } else { 0 });
            close();
        }
        if cached == expected {
            have valid == rest by close();
            have rest == 1 by close();
            if sibling == 1 {
                have rest == above by close();
                have above == 1 by close();
                if ancestors == 1 {
                    close();
                } else {
                    have above == 0 by {
                        rewrite(above, if ancestors == 1 { 1 } else { 0 });
                        close();
                    }
                    have above != 1 by { rewrite(above, 0); close(); }
                    close();
                }
            } else {
                have rest == 0 by {
                    rewrite(rest, if sibling == 1 { above } else { 0 });
                    close();
                }
                have rest != 1 by { rewrite(rest, 0); close(); }
                close();
            }
        } else {
            have valid == 0 by {
                rewrite(valid, if cached == expected { rest } else { 0 });
                close();
            }
            have valid != 1 by { rewrite(valid, 0); close(); }
            close();
        }
    }
}

// If recomputation leaves the hole's cached size unchanged, no ancestor write
// is needed: every remaining cached count is still correct.
theorem sized_context_early_stop(ctx: SizedContext, sub: SizedTree, previous: int32) {
    requires sized_counts_valid(sub) == 1;
    requires sized_value(sub) == previous;
    requires sized_context_valid(ctx, to_integer(previous)) == 1;
    ensures sized_counts_valid(sized_plug(ctx, sub)) == 1 by {
        let ih = induct(ctx);
        match ctx {
            SizedContext::Top => {
                reveal(sized_plug(SizedContext::Top, sub));
                rewrite(sized_plug(SizedContext::Top(), sub), sub);
                close();
            },
            SizedContext::Left(node, parent, color, value, sibling, up) => {
                reveal(sized_context_valid(SizedContext::Left(node, parent, color, value, sibling, up), to_integer(previous)));
                have (if to_integer(value) == 1 + to_integer(previous) + to_integer(sized_value(sibling)) {
                    if sized_counts_valid(sibling) == 1 {
                        if sized_context_valid(up, to_integer(value)) == 1 { 1 } else { 0 }
                    } else { 0 }
                } else { 0 }) == 1 by close();
                apply(sized_context_valid_checks(to_integer(value), 1 + to_integer(previous) + to_integer(sized_value(sibling)),
                    sized_counts_valid(sibling), sized_context_valid(up, to_integer(value))));
                have to_integer(value) == 1 + to_integer(previous) + to_integer(sized_value(sibling)) by close();
                have sized_counts_valid(sibling) == 1 by close();
                have sized_context_valid(up, to_integer(value)) == 1 by close();
                have sized_counts_valid(SizedTree::Node(node, parent, color, value, sub, sibling)) == 1 by {
                    reveal(sized_counts_valid(SizedTree::Node(node, parent, color, value, sub, sibling)));
                    rewrite(sized_counts_valid(SizedTree::Node(node, parent, color, value, sub, sibling)), ((if to_integer(value) == (1 + to_integer(sized_value(sub)) + to_integer(sized_value(sibling))) { (if sized_counts_valid(sub) == 1 { (if sized_counts_valid(sibling) == 1 { 1 } else { 0 }) } else { 0 }) } else { 0 }) as int32));
                    rewrite(sized_value(sub), previous);
                    deduce(
                        to_integer(value) == 1 + to_integer(previous) + to_integer(sized_value(sibling)),
                        sized_counts_valid(sub) == 1,
                        sized_counts_valid(sibling) == 1
                    );
                }
                have sized_value(SizedTree::Node(node, parent, color, value, sub, sibling)) == value by {
                    reveal(sized_value(SizedTree::Node(node, parent, color, value, sub, sibling))); close();
                }
                apply(ih(up, SizedTree::Node(node, parent, color, value, sub, sibling), value));
                reveal(sized_plug(SizedContext::Left(node, parent, color, value, sibling, up), sub));
                rewrite(sized_plug(SizedContext::Left(node, parent, color, value, sibling, up), sub), sized_plug(up, SizedTree::Node(node, parent, color, value, sub, sibling)));
                close();
            },
            SizedContext::Right(node, parent, color, value, sibling, up) => {
                reveal(sized_context_valid(SizedContext::Right(node, parent, color, value, sibling, up), to_integer(previous)));
                have (if to_integer(value) == 1 + to_integer(sized_value(sibling)) + to_integer(previous) {
                    if sized_counts_valid(sibling) == 1 {
                        if sized_context_valid(up, to_integer(value)) == 1 { 1 } else { 0 }
                    } else { 0 }
                } else { 0 }) == 1 by close();
                apply(sized_context_valid_checks(to_integer(value), 1 + to_integer(sized_value(sibling)) + to_integer(previous),
                    sized_counts_valid(sibling), sized_context_valid(up, to_integer(value))));
                have to_integer(value) == 1 + to_integer(sized_value(sibling)) + to_integer(previous) by close();
                have sized_counts_valid(sibling) == 1 by close();
                have sized_context_valid(up, to_integer(value)) == 1 by close();
                have sized_counts_valid(SizedTree::Node(node, parent, color, value, sibling, sub)) == 1 by {
                    reveal(sized_counts_valid(SizedTree::Node(node, parent, color, value, sibling, sub)));
                    rewrite(sized_counts_valid(SizedTree::Node(node, parent, color, value, sibling, sub)), ((if to_integer(value) == (1 + to_integer(sized_value(sibling)) + to_integer(sized_value(sub))) { (if sized_counts_valid(sibling) == 1 { (if sized_counts_valid(sub) == 1 { 1 } else { 0 }) } else { 0 }) } else { 0 }) as int32));
                    rewrite(sized_value(sub), previous);
                    deduce(
                        to_integer(value) == 1 + to_integer(sized_value(sibling)) + to_integer(previous),
                        sized_counts_valid(sub) == 1,
                        sized_counts_valid(sibling) == 1
                    );
                }
                have sized_value(SizedTree::Node(node, parent, color, value, sibling, sub)) == value by {
                    reveal(sized_value(SizedTree::Node(node, parent, color, value, sibling, sub))); close();
                }
                apply(ih(up, SizedTree::Node(node, parent, color, value, sibling, sub), value));
                reveal(sized_plug(SizedContext::Right(node, parent, color, value, sibling, up), sub));
                rewrite(sized_plug(SizedContext::Right(node, parent, color, value, sibling, up), sub), sized_plug(up, SizedTree::Node(node, parent, color, value, sibling, sub)));
                close();
            },
        }
    }
}

// A bound on the reconstructed tree also bounds every visited subtree. This
// lets propagation reuse the original whole-tree bound for checked size sums.
theorem sized_plug_contains_focus(ctx: SizedContext, sub: SizedTree) {
    ensures rb_subtree_size(sized_shape(sub)) <= rb_subtree_size(sized_shape(sized_plug(ctx, sub))) by {
        let ih = induct(ctx);
        match ctx {
            SizedContext::Top => {
                reveal(sized_plug(SizedContext::Top, sub));
                rewrite(sized_plug(SizedContext::Top(), sub), sub);
                close();
            },
            SizedContext::Left(node, parent, color, value, sibling, up) => {
                apply(rb_subtree_size_nonnegative(sized_shape(sibling)));
                have rb_subtree_size(sized_shape(sub)) <= rb_subtree_size(sized_shape(SizedTree::Node(node, parent, color, value, sub, sibling))) by {
                    reveal(sized_shape(SizedTree::Node(node, parent, color, value, sub, sibling)));
                    rewrite(sized_shape(SizedTree::Node(node, parent, color, value, sub, sibling)), RbTree::Node(node, parent, color, sized_shape(sub), sized_shape(sibling)));
                    reveal(rb_subtree_size(RbTree::Node(node, parent, color, sized_shape(sub), sized_shape(sibling))));
                    rewrite(rb_subtree_size(RbTree::Node(node, parent, color, sized_shape(sub), sized_shape(sibling))), ((rb_subtree_size(sized_shape(sub)) + rb_subtree_size(sized_shape(sibling)) + 1) : Integer));
                    deduce(rb_subtree_size(sized_shape(sibling)) >= 0);
                }
                apply(ih(up, SizedTree::Node(node, parent, color, value, sub, sibling)));
                have rb_subtree_size(sized_shape(sub)) <= rb_subtree_size(sized_shape(sized_plug(up, SizedTree::Node(node, parent, color, value, sub, sibling)))) by {
                    deduce(
                        rb_subtree_size(sized_shape(sub)) <= rb_subtree_size(sized_shape(SizedTree::Node(node, parent, color, value, sub, sibling))),
                        rb_subtree_size(sized_shape(SizedTree::Node(node, parent, color, value, sub, sibling))) <= rb_subtree_size(sized_shape(sized_plug(up, SizedTree::Node(node, parent, color, value, sub, sibling))))
                    );
                }
                reveal(sized_plug(SizedContext::Left(node, parent, color, value, sibling, up), sub));
                rewrite(sized_plug(SizedContext::Left(node, parent, color, value, sibling, up), sub), sized_plug(up, SizedTree::Node(node, parent, color, value, sub, sibling)));
                close();
            },
            SizedContext::Right(node, parent, color, value, sibling, up) => {
                apply(rb_subtree_size_nonnegative(sized_shape(sibling)));
                have rb_subtree_size(sized_shape(sub)) <= rb_subtree_size(sized_shape(SizedTree::Node(node, parent, color, value, sibling, sub))) by {
                    reveal(sized_shape(SizedTree::Node(node, parent, color, value, sibling, sub)));
                    rewrite(sized_shape(SizedTree::Node(node, parent, color, value, sibling, sub)), RbTree::Node(node, parent, color, sized_shape(sibling), sized_shape(sub)));
                    reveal(rb_subtree_size(RbTree::Node(node, parent, color, sized_shape(sibling), sized_shape(sub))));
                    rewrite(rb_subtree_size(RbTree::Node(node, parent, color, sized_shape(sibling), sized_shape(sub))), ((rb_subtree_size(sized_shape(sibling)) + rb_subtree_size(sized_shape(sub)) + 1) : Integer));
                    deduce(rb_subtree_size(sized_shape(sibling)) >= 0);
                }
                apply(ih(up, SizedTree::Node(node, parent, color, value, sibling, sub)));
                have rb_subtree_size(sized_shape(sub)) <= rb_subtree_size(sized_shape(sized_plug(up, SizedTree::Node(node, parent, color, value, sibling, sub)))) by {
                    deduce(
                        rb_subtree_size(sized_shape(sub)) <= rb_subtree_size(sized_shape(SizedTree::Node(node, parent, color, value, sibling, sub))),
                        rb_subtree_size(sized_shape(SizedTree::Node(node, parent, color, value, sibling, sub))) <= rb_subtree_size(sized_shape(sized_plug(up, SizedTree::Node(node, parent, color, value, sibling, sub))))
                    );
                }
                reveal(sized_plug(SizedContext::Right(node, parent, color, value, sibling, up), sub));
                rewrite(sized_plug(SizedContext::Right(node, parent, color, value, sibling, up), sub), sized_plug(up, SizedTree::Node(node, parent, color, value, sibling, sub)));
                close();
            },
        }
    }
}

// Recomputing metadata leaves the surrounding tree shape unchanged.
theorem sized_plug_same_shape(ctx: SizedContext, before: SizedTree, after: SizedTree) {
    requires sized_shape(before) == sized_shape(after);
    ensures sized_shape(sized_plug(ctx, before)) == sized_shape(sized_plug(ctx, after)) by {
        apply(sized_plug_preserves_shape(ctx, before));
        apply(sized_plug_preserves_shape(ctx, after));
        rewrite(sized_shape(sized_plug(ctx, before)), plug(sized_context_shape(ctx), sized_shape(before)));
        rewrite(sized_shape(sized_plug(ctx, after)), plug(sized_context_shape(ctx), sized_shape(after)));
        rewrite(sized_shape(before), sized_shape(after)); close();
    }
}
