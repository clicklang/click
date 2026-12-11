// Exact left-only path from a deeper successor to the original right child.
import "rbtree_erase_child.click";
import "rbtree_model.click";

spec enum EraseSpine {
    Top,
    Left(struct rb_node*, struct rb_node*, Color, RbTree, EraseSpine),
}

function erase_context(spine: EraseSpine) -> Context decreases spine {
    match spine {
        EraseSpine::Top => Context::Top,
        EraseSpine::Left(identity, grandparent, color, sibling, up) =>
            Context::Left(identity, grandparent, color, sibling, erase_context(up)),
    }
}

// The path ends at anchor->rb_left, leaving anchor's other fields available.

function erase_spine_depth(ctx: EraseSpine) -> Integer
    decreases ctx
{
    match ctx {
        EraseSpine::Top => 0,
        EraseSpine::Left(identity, grandparent, color, sibling_model, up_model) =>
            erase_spine_depth(up_model) + 1,
    }
}

theorem erase_spine_depth_is_nonnegative(ctx: EraseSpine) {
    ensures 0 <= erase_spine_depth(ctx) by {
        let ih = induct(ctx);
        match ctx {
            EraseSpine::Top => {
                reveal(erase_spine_depth(EraseSpine::Top));
                rewrite(erase_spine_depth(EraseSpine::Top), (0 : Integer));
                close();
            }
            EraseSpine::Left(identity, grandparent, color, sibling_model, up_model) => {
                apply(ih(up_model));
                reveal(erase_spine_depth(EraseSpine::Left(identity, grandparent, color, sibling_model, up_model)));
                rewrite(erase_spine_depth(EraseSpine::Left(identity, grandparent, color, sibling_model, up_model)), ((erase_spine_depth(up_model) + 1) : Integer));
                deduce(0 <= erase_spine_depth(up_model));
            }
        }
    }
}

theorem erase_parent_consistent_parent_is(t: RbTree, p: struct rb_node*) {
    requires rb_parent_consistent(t, p) == 1;
    ensures rb_parent_is(t, p) == 1 by {
        let ih = induct(t);
        match t {
            RbTree::Empty => {
                reveal(rb_parent_is(RbTree::Empty, p));
                rewrite(rb_parent_is(RbTree::Empty, p), (1 as int32));
                close();
            }
            RbTree::Node(node, parent, color, left, right) => {
                apply(rb_parent_consistent_node_parent(node, parent, color, left, right, p));
                apply(rb_parent_is_node_is(node, parent, color, left, right, p));
                rewrite(rb_parent_is(RbTree::Node(node, parent, color, left, right), p), rb_node_is(parent, p));
                close();
            }
        }
    }
}

theorem erase_spine_minimum(spine: EraseSpine, tree: RbTree) {
    requires tree != RbTree::Empty;
    ensures rb_minimum(plug(erase_context(spine), tree)) == rb_minimum(tree) by {
        let ih = induct(spine);
        match spine {
            EraseSpine::Top => {
                reveal(erase_context(EraseSpine::Top));
                rewrite(erase_context(EraseSpine::Top), Context::Top());
                reveal(plug(Context::Top, tree));
                rewrite(plug(Context::Top, tree), tree); close();
            }
            EraseSpine::Left(identity, parent, color, sibling, up) => {
                have RbTree::Node(identity, parent, color, tree, sibling) != RbTree::Empty;
                apply(ih(up, RbTree::Node(identity, parent, color, tree, sibling)));
                apply(rb_minimum_nonempty_left(identity, parent, color, tree, sibling));
                reveal(erase_context(EraseSpine::Left(identity, parent, color, sibling, up)));
                rewrite(erase_context(EraseSpine::Left(identity, parent, color, sibling, up)), Context::Left(identity, parent, color, sibling, erase_context(up)));
                reveal(plug(Context::Left(identity, parent, color, sibling, erase_context(up)), tree));
                rewrite(plug(Context::Left(identity, parent, color, sibling, erase_context(up)), tree), plug(erase_context(up), RbTree::Node(identity, parent, color, tree, sibling)));
                rewrite(rb_minimum(plug(erase_context(up), RbTree::Node(identity, parent, color, tree, sibling))), rb_minimum(RbTree::Node(identity, parent, color, tree, sibling)));
                close();
            }
        }
    }
}

// Cutting the minimum below a left-only spine leaves its ancestor frames intact.

theorem erase_spine_remove_min_blackened(spine: EraseSpine, tree: RbTree) {
    requires tree != RbTree::Empty;
    ensures rb_remove_min_blackened(plug(erase_context(spine), tree))
        == plug(erase_context(spine), rb_remove_min_blackened(tree)) by {
        let ih = induct(spine);
        match spine {
            EraseSpine::Top => {
                reveal(erase_context(EraseSpine::Top));
                rewrite(erase_context(EraseSpine::Top), Context::Top());
                reveal(plug(Context::Top, tree));
                rewrite(plug(Context::Top, tree), tree);
                reveal(plug(Context::Top, rb_remove_min_blackened(tree)));
                rewrite(plug(Context::Top, rb_remove_min_blackened(tree)), rb_remove_min_blackened(tree)); close();
            }
            EraseSpine::Left(identity, parent, color, sibling, up) => {
                have RbTree::Node(identity, parent, color, tree, sibling) != RbTree::Empty;
                apply(ih(up, RbTree::Node(identity, parent, color, tree, sibling)));
                apply(rb_remove_min_blackened_nonempty_left(identity, parent, color, tree, sibling));
                reveal(erase_context(EraseSpine::Left(identity, parent, color, sibling, up)));
                rewrite(erase_context(EraseSpine::Left(identity, parent, color, sibling, up)), Context::Left(identity, parent, color, sibling, erase_context(up)));
                reveal(plug(Context::Left(identity, parent, color, sibling, erase_context(up)), tree));
                rewrite(plug(Context::Left(identity, parent, color, sibling, erase_context(up)), tree), plug(erase_context(up), RbTree::Node(identity, parent, color, tree, sibling)));
                reveal(plug(Context::Left(identity, parent, color, sibling, erase_context(up)), rb_remove_min_blackened(tree)));
                rewrite(plug(Context::Left(identity, parent, color, sibling, erase_context(up)), rb_remove_min_blackened(tree)), plug(erase_context(up), RbTree::Node(identity, parent, color, rb_remove_min_blackened(tree), sibling)));
                rewrite(rb_remove_min_blackened(plug(erase_context(up), RbTree::Node(identity, parent, color, tree, sibling))), plug(erase_context(up), rb_remove_min_blackened(RbTree::Node(identity, parent, color, tree, sibling))));
                rewrite(rb_remove_min_blackened(RbTree::Node(identity, parent, color, tree, sibling)), RbTree::Node(identity, parent, color, rb_remove_min_blackened(tree), sibling));
                close();
            }
        }
    }
}

function erase_spine_parent(spine: EraseSpine, anchor: struct rb_node*) -> struct rb_node* {
    match spine {
        EraseSpine::Top => anchor,
        EraseSpine::Left(identity, grandparent, color, sibling, up) => identity,
    }
}

// The spine one frame up from `spine`'s focus.
function erase_spine_up(spine: EraseSpine) -> EraseSpine {
    match spine {
        EraseSpine::Top => EraseSpine::Top,
        EraseSpine::Left(identity, grandparent, color, sibling, up) => up,
    }
}

theorem erase_spine_focus_parent_consistent(spine: EraseSpine, tree: RbTree, anchor: struct rb_node*) {
    requires rb_parent_consistent(plug(erase_context(spine), tree), anchor) == 1;
    ensures rb_parent_consistent(tree, erase_spine_parent(spine, anchor)) == 1 by {
        let ih = induct(spine);
        match spine {
            EraseSpine::Top => {
                reveal(erase_spine_parent(EraseSpine::Top, anchor));
                rewrite(erase_spine_parent(EraseSpine::Top, anchor), anchor);
                have plug(erase_context(EraseSpine::Top), tree) == tree by {
                    reveal(erase_context(EraseSpine::Top));
                    rewrite(erase_context(EraseSpine::Top), Context::Top()); reveal(plug(Context::Top, tree)); rewrite(plug(Context::Top, tree), tree); close();
                }
                rewrite(tree, plug(erase_context(EraseSpine::Top), tree)); close();
            },
            EraseSpine::Left(identity, parent, color, sibling, up) => {
                have erase_context(EraseSpine::Left(identity, parent, color, sibling, up)) == Context::Left(identity, parent, color, sibling, erase_context(up));
                have rb_parent_consistent(plug(Context::Left(identity, parent, color, sibling, erase_context(up)), tree), anchor) == 1;
                apply(plug_parent_consistent_ctx(Context::Left(identity, parent, color, sibling, erase_context(up)), tree, anchor));
                apply(ctx_consistent_left_focus(identity, parent, color, sibling, erase_context(up), tree, anchor));
                reveal(erase_spine_parent(EraseSpine::Left(identity, parent, color, sibling, up), anchor));
                rewrite(erase_spine_parent(EraseSpine::Left(identity, parent, color, sibling, up), anchor), identity); close();
            },
        }
    }
}

// The path with its innermost left link exposed for the C successor splice.

function erase_minimum_identity(minimum: RbMinimum) -> struct rb_node* {
    match minimum {
        RbMinimum::Absent => 0,
        RbMinimum::Found(identity, color, child) => identity,
    }
}

function erase_minimum_child(minimum: RbMinimum) -> RbTree {
    match minimum {
        RbMinimum::Absent => RbTree::Empty,
        RbMinimum::Found(identity, color, child) => child,
    }
}

function erase_minimum_color(minimum: RbMinimum) -> Color {
    match minimum {
        RbMinimum::Absent => Color::Black,
        RbMinimum::Found(identity, color, child) => color,
    }
}

theorem erase_spine_min_parent(spine: EraseSpine, tree: RbTree) {
    requires tree != RbTree::Empty;
    ensures rb_min_parent(plug(erase_context(spine), tree)) == rb_min_parent(tree) by {
        let ih = induct(spine);
        match spine {
            EraseSpine::Top => {
                reveal(erase_context(EraseSpine::Top));
                rewrite(erase_context(EraseSpine::Top), Context::Top());
                reveal(plug(Context::Top, tree));
                rewrite(plug(Context::Top, tree), tree); close();
            }
            EraseSpine::Left(identity, parent, color, sibling, up) => {
                have RbTree::Node(identity, parent, color, tree, sibling) != RbTree::Empty;
                apply(ih(up, RbTree::Node(identity, parent, color, tree, sibling)));
                apply(rb_min_parent_nonempty_left(identity, parent, color, tree, sibling));
                reveal(erase_context(EraseSpine::Left(identity, parent, color, sibling, up)));
                rewrite(erase_context(EraseSpine::Left(identity, parent, color, sibling, up)), Context::Left(identity, parent, color, sibling, erase_context(up)));
                reveal(plug(Context::Left(identity, parent, color, sibling, erase_context(up)), tree));
                rewrite(plug(Context::Left(identity, parent, color, sibling, erase_context(up)), tree), plug(erase_context(up), RbTree::Node(identity, parent, color, tree, sibling)));
                rewrite(rb_min_parent(plug(erase_context(up), RbTree::Node(identity, parent, color, tree, sibling))), rb_min_parent(RbTree::Node(identity, parent, color, tree, sibling)));
                close();
            }
        }
    }
}

theorem erase_spine_min_context(spine: EraseSpine, tree: RbTree, outer: Context) {
    requires tree != RbTree::Empty;
    ensures rb_min_context(plug(erase_context(spine), tree), outer)
        == rb_min_context(tree, ctx_concat(erase_context(spine), outer)) by {
        let ih = induct(spine);
        match spine {
            EraseSpine::Top => {
                reveal(erase_context(EraseSpine::Top));
                rewrite(erase_context(EraseSpine::Top), Context::Top());
                reveal(plug(Context::Top, tree));
                rewrite(plug(Context::Top, tree), tree);
                reveal(ctx_concat(Context::Top, outer));
                rewrite(ctx_concat(Context::Top, outer), outer); close();
            }
            EraseSpine::Left(identity, parent, color, sibling, up) => {
                have RbTree::Node(identity, parent, color, tree, sibling) != RbTree::Empty;
                apply(ih(up, RbTree::Node(identity, parent, color, tree, sibling), outer));
                apply(rb_min_context_nonempty_left(identity, parent, color, tree, sibling,
                    ctx_concat(erase_context(up), outer)));
                reveal(erase_context(EraseSpine::Left(identity, parent, color, sibling, up)));
                rewrite(erase_context(EraseSpine::Left(identity, parent, color, sibling, up)), Context::Left(identity, parent, color, sibling, erase_context(up)));
                reveal(plug(Context::Left(identity, parent, color, sibling, erase_context(up)), tree));
                rewrite(plug(Context::Left(identity, parent, color, sibling, erase_context(up)), tree), plug(erase_context(up), RbTree::Node(identity, parent, color, tree, sibling)));
                reveal(ctx_concat(Context::Left(identity, parent, color, sibling, erase_context(up)), outer));
                rewrite(ctx_concat(Context::Left(identity, parent, color, sibling, erase_context(up)), outer), Context::Left(identity, parent, color, sibling, ctx_concat(erase_context(up), outer)));
                rewrite(rb_min_context(plug(erase_context(up), RbTree::Node(identity, parent, color, tree, sibling)), outer), rb_min_context(RbTree::Node(identity, parent, color, tree, sibling), ctx_concat(erase_context(up), outer)));
                close();
            }
        }
    }
}

function erase_spine_links(spine: EraseSpine, anchor: struct rb_node*) -> int32
    decreases spine
{
    match spine {
        EraseSpine::Top => 1,
        EraseSpine::Left(identity, parent, color, sibling, up) =>
            if parent == erase_spine_parent(up, anchor) { erase_spine_links(up, anchor) } else { 0 },
    }
}

theorem erase_spine_links_from_tree(spine: EraseSpine, tree: RbTree, anchor: struct rb_node*) {
    requires rb_parent_consistent(plug(erase_context(spine), tree), anchor) == 1;
    ensures erase_spine_links(spine, anchor) == 1 by {
        let ih = induct(spine);
        match spine {
            EraseSpine::Top => { reveal(erase_spine_links(EraseSpine::Top, anchor)); rewrite(erase_spine_links(EraseSpine::Top, anchor), (1 as int32)); close(); }
            EraseSpine::Left(identity, parent, color, sibling, up) => {
                have plug(erase_context(EraseSpine::Left(identity, parent, color, sibling, up)), tree)
                    == plug(erase_context(up), RbTree::Node(identity, parent, color, tree, sibling)) by {
                    reveal(erase_context(EraseSpine::Left(identity, parent, color, sibling, up)));
                    rewrite(erase_context(EraseSpine::Left(identity, parent, color, sibling, up)), Context::Left(identity, parent, color, sibling, erase_context(up)));
                    reveal(plug(Context::Left(identity, parent, color, sibling, erase_context(up)), tree));
                    rewrite(plug(Context::Left(identity, parent, color, sibling, erase_context(up)), tree), plug(erase_context(up), RbTree::Node(identity, parent, color, tree, sibling))); close();
                }
                apply(ih(up, RbTree::Node(identity, parent, color, tree, sibling), anchor));
                have rb_parent_consistent(plug(erase_context(up), RbTree::Node(identity, parent, color, tree, sibling)), anchor) == 1;
                apply(erase_spine_focus_parent_consistent(up, RbTree::Node(identity, parent, color, tree, sibling), anchor));
                apply(erase_parent_consistent_parent_is(RbTree::Node(identity, parent, color, tree, sibling), erase_spine_parent(up, anchor)));
                apply(rb_parent_is_node_parent(identity, parent, color, tree, sibling, erase_spine_parent(up, anchor)));
                reveal(erase_spine_links(EraseSpine::Left(identity, parent, color, sibling, up), anchor));
                rewrite(erase_spine_links(EraseSpine::Left(identity, parent, color, sibling, up), anchor), ((if parent == erase_spine_parent(up, anchor) { erase_spine_links(up, anchor) } else { 0 }) as int32));
                rewrite(parent, erase_spine_parent(up, anchor));
                rewrite(erase_spine_links(up, anchor), 1); close();
            }
        }
    }
}

theorem erase_spine_context_parent(spine: EraseSpine, anchor: struct rb_node*, parent: struct rb_node*,
        color: Color, sibling: RbTree, above: Context) {
    ensures ctx_node_is(ctx_concat(erase_context(spine), Context::Left(anchor, parent, color, sibling, above)),
        erase_spine_parent(spine, anchor)) == 1 by {
        let ih = induct(spine);
        match spine {
            EraseSpine::Top => {
                reveal(erase_context(EraseSpine::Top));
                rewrite(erase_context(EraseSpine::Top), Context::Top());
                reveal(erase_spine_parent(EraseSpine::Top, anchor));
                rewrite(erase_spine_parent(EraseSpine::Top, anchor), anchor);
                reveal(ctx_concat(Context::Top, Context::Left(anchor, parent, color, sibling, above)));
                rewrite(ctx_concat(Context::Top, Context::Left(anchor, parent, color, sibling, above)), Context::Left(anchor, parent, color, sibling, above));
                reveal(ctx_node_is(Context::Left(anchor, parent, color, sibling, above), anchor));
                rewrite(ctx_node_is(Context::Left(anchor, parent, color, sibling, above), anchor), ((if anchor == anchor { 1 } else { 0 }) as int32)); close();
            }
            EraseSpine::Left(id, gp, c, s, up) => {
                reveal(erase_context(EraseSpine::Left(id, gp, c, s, up)));
                rewrite(erase_context(EraseSpine::Left(id, gp, c, s, up)), Context::Left(id, gp, c, s, erase_context(up)));
                reveal(erase_spine_parent(EraseSpine::Left(id, gp, c, s, up), anchor));
                rewrite(erase_spine_parent(EraseSpine::Left(id, gp, c, s, up), anchor), id);
                reveal(ctx_concat(Context::Left(id, gp, c, s, erase_context(up)), Context::Left(anchor, parent, color, sibling, above)));
                rewrite(ctx_concat(Context::Left(id, gp, c, s, erase_context(up)), Context::Left(anchor, parent, color, sibling, above)), Context::Left(id, gp, c, s, ctx_concat(erase_context(up), Context::Left(anchor, parent, color, sibling, above))));
                reveal(ctx_node_is(Context::Left(id, gp, c, s,
                    ctx_concat(erase_context(up), Context::Left(anchor, parent, color, sibling, above))), id));
                rewrite(ctx_node_is(Context::Left(id, gp, c, s,
                    ctx_concat(erase_context(up), Context::Left(anchor, parent, color, sibling, above))), id), ((if id == id { 1 } else { 0 }) as int32)); close();
            }
        }
    }
    ensures ctx_concat(erase_context(spine), Context::Left(anchor, parent, color, sibling, above))
        == ctx_reroot(ctx_concat(erase_context(spine), Context::Left(anchor, parent, color, sibling, above)),
            erase_spine_parent(spine, anchor)) by {
        let ih = induct(spine);
        match spine {
            EraseSpine::Top => {
                reveal(erase_context(EraseSpine::Top));
                rewrite(erase_context(EraseSpine::Top), Context::Top());
                reveal(erase_spine_parent(EraseSpine::Top, anchor));
                rewrite(erase_spine_parent(EraseSpine::Top, anchor), anchor);
                reveal(ctx_concat(Context::Top, Context::Left(anchor, parent, color, sibling, above)));
                rewrite(ctx_concat(Context::Top, Context::Left(anchor, parent, color, sibling, above)), Context::Left(anchor, parent, color, sibling, above));
                reveal(ctx_reroot(Context::Left(anchor, parent, color, sibling, above), anchor));
                rewrite(ctx_reroot(Context::Left(anchor, parent, color, sibling, above), anchor), Context::Left(anchor, parent, color, sibling, above)); close();
            }
            EraseSpine::Left(id, gp, c, s, up) => {
                reveal(erase_context(EraseSpine::Left(id, gp, c, s, up)));
                rewrite(erase_context(EraseSpine::Left(id, gp, c, s, up)), Context::Left(id, gp, c, s, erase_context(up)));
                reveal(erase_spine_parent(EraseSpine::Left(id, gp, c, s, up), anchor));
                rewrite(erase_spine_parent(EraseSpine::Left(id, gp, c, s, up), anchor), id);
                reveal(ctx_concat(Context::Left(id, gp, c, s, erase_context(up)), Context::Left(anchor, parent, color, sibling, above)));
                rewrite(ctx_concat(Context::Left(id, gp, c, s, erase_context(up)), Context::Left(anchor, parent, color, sibling, above)), Context::Left(id, gp, c, s, ctx_concat(erase_context(up), Context::Left(anchor, parent, color, sibling, above))));
                reveal(ctx_reroot(Context::Left(id, gp, c, s,
                    ctx_concat(erase_context(up), Context::Left(anchor, parent, color, sibling, above))), id));
                rewrite(ctx_reroot(Context::Left(id, gp, c, s,
                    ctx_concat(erase_context(up), Context::Left(anchor, parent, color, sibling, above))), id), Context::Left(id, gp, c, s, ctx_concat(erase_context(up), Context::Left(anchor, parent, color, sibling, above)))); close();
            }
        }
    }
}

spec enum EraseAnchorFrame {
    At(struct rb_node*, Color, RbTree, Context),
}

function erase_anchor_context(anchor: struct rb_node*, frame: EraseAnchorFrame) -> Context {
    match frame {
        EraseAnchorFrame::At(parent, color, sibling, above) => Context::Left(anchor, parent, color, sibling, above),
    }
}

// Parent facts shared by deeper successor transplants at any tree position.
theorem packed_parent_word(p: struct rb_node*, word: uint64) {
    requires aligned(p, 8);
    ensures (((word & 1) | address(p)) & 1) == (word & 1) by {
        deduce(aligned(p, 8));
    }
    ensures ((word & 1) | address(p)) == address(p) + (((word & 1) | address(p)) & 1) by {
        have (((word & 1) | address(p)) & 1) == (word & 1) by { deduce(aligned(p, 8)); }
        rewrite((((word & 1) | address(p)) & 1), (word & 1));
        deduce(aligned(p, 8));
    }
}

theorem erase_context_parent(ctx: Context, node: struct rb_node*, parent: struct rb_node*,
    color: Color, left: RbTree, right: RbTree) {
    requires ctx_consistent(ctx, RbTree::Node(node, parent, color, left, right), 0) == 1;
    ensures ctx_node_is(ctx, parent) == 1 by {
        let ih = induct(ctx);
        match ctx {
            Context::Top => {
                apply(ctx_consistent_top(RbTree::Node(node, parent, color, left, right), 0));
                apply(rb_parent_consistent_node_fixes_parent(node, parent, color, left, right, 0));
                reveal(ctx_node_is(Context::Top, parent));
                rewrite(ctx_node_is(Context::Top, parent), ((if parent == 0 { 1 } else { 0 }) as int32));
                close();
            }
            Context::Left(id, gp, c, sibling, up) => {
                apply(ctx_consistent_left_focus(id, gp, c, sibling, up, RbTree::Node(node, parent, color, left, right), 0));
                apply(rb_parent_consistent_node_fixes_parent(node, parent, color, left, right, id));
                reveal(ctx_node_is(Context::Left(id, gp, c, sibling, up), parent));
                rewrite(ctx_node_is(Context::Left(id, gp, c, sibling, up), parent), ((if parent == id { 1 } else { 0 }) as int32));
                close();
            }
            Context::Right(id, gp, c, sibling, up) => {
                apply(ctx_consistent_right_focus(id, gp, c, sibling, up, RbTree::Node(node, parent, color, left, right), 0));
                apply(rb_parent_consistent_node_fixes_parent(node, parent, color, left, right, id));
                reveal(ctx_node_is(Context::Right(id, gp, c, sibling, up), parent));
                rewrite(ctx_node_is(Context::Right(id, gp, c, sibling, up), parent), ((if parent == id { 1 } else { 0 }) as int32));
                close();
            }
        }
    }
    ensures ctx == ctx_reroot(ctx, parent) by {
        let ih = induct(ctx);
        match ctx {
            Context::Top => {
                apply(ctx_consistent_top(RbTree::Node(node, parent, color, left, right), 0));
                apply(rb_parent_consistent_node_fixes_parent(node, parent, color, left, right, 0));
                reveal(ctx_reroot(Context::Top, parent));
                rewrite(ctx_reroot(Context::Top, parent), Context::Top());
                close();
            }
            Context::Left(id, gp, c, sibling, up) => {
                apply(ctx_consistent_left_focus(id, gp, c, sibling, up, RbTree::Node(node, parent, color, left, right), 0));
                apply(rb_parent_consistent_node_fixes_parent(node, parent, color, left, right, id));
                reveal(ctx_reroot(Context::Left(id, gp, c, sibling, up), parent));
                rewrite(ctx_reroot(Context::Left(id, gp, c, sibling, up), parent), Context::Left(parent, gp, c, sibling, up));
                rewrite(parent, id); close();
            }
            Context::Right(id, gp, c, sibling, up) => {
                apply(ctx_consistent_right_focus(id, gp, c, sibling, up, RbTree::Node(node, parent, color, left, right), 0));
                apply(rb_parent_consistent_node_fixes_parent(node, parent, color, left, right, id));
                reveal(ctx_reroot(Context::Right(id, gp, c, sibling, up), parent));
                rewrite(ctx_reroot(Context::Right(id, gp, c, sibling, up), parent), Context::Right(parent, gp, c, sibling, up));
                rewrite(parent, id); close();
            }
        }
    }
    ensures rb_parent_consistent(RbTree::Node(node, parent, color, left, right), parent) == 1 by {
        apply(ctx_consistent_node_children(ctx, node, parent, color, left, right, 0));
        have parent == parent;
        apply(rb_node_is_equal(parent, parent));
        apply(rb_parent_consistent_node(node, parent, color, left, right, parent));
        close();
    }
}
