import "rbtree_erase_splice.click";

function splice_black_leaf(node: struct rb_node*, parent: struct rb_node*) -> RbTree {
    RbTree::Node(node, parent, Color::Black, RbTree::Empty, RbTree::Empty)
}

theorem splice_black_leaf_facts(node: struct rb_node*, parent: struct rb_node*) {
    ensures is_rb(splice_black_leaf(node, parent)) == 1 by {
        reveal(splice_black_leaf(node, parent));
        rewrite(splice_black_leaf(node, parent), RbTree::Node(node, parent, Color::Black(), RbTree::Empty(), RbTree::Empty()));
        reveal(is_rb(RbTree::Node(node, parent, Color::Black, RbTree::Empty, RbTree::Empty)));
        rewrite(is_rb(RbTree::Node(node, parent, Color::Black, RbTree::Empty, RbTree::Empty)), ((if is_rb(RbTree::Empty()) == 1 { (if is_rb(RbTree::Empty()) == 1 { (if black_height(RbTree::Empty()) == black_height(RbTree::Empty()) { match Color::Black() { Color::Red() => (if rb_root_black(RbTree::Empty()) == 1 { rb_root_black(RbTree::Empty()) } else { 0 }), Color::Black() => 1 } } else { 0 }) } else { 0 }) } else { 0 }) as int32));
        reveal(is_rb(RbTree::Empty));
        rewrite(is_rb(RbTree::Empty), (1 as int32));
        close();
    }

    ensures black_height(splice_black_leaf(node, parent)) == Nat::Succ(Nat::Zero) by {
        reveal(splice_black_leaf(node, parent));
        rewrite(splice_black_leaf(node, parent), RbTree::Node(node, parent, Color::Black(), RbTree::Empty(), RbTree::Empty()));
        reveal(black_height(RbTree::Node(node, parent, Color::Black, RbTree::Empty, RbTree::Empty)));
        rewrite(black_height(RbTree::Node(node, parent, Color::Black, RbTree::Empty, RbTree::Empty)), Nat::Succ(black_height(RbTree::Empty())));
        reveal(black_height(RbTree::Empty));
        rewrite(black_height(RbTree::Empty), Nat::Zero());
        close();
    }

    ensures rb_root_black(splice_black_leaf(node, parent)) == 1 by {
        reveal(splice_black_leaf(node, parent));
        rewrite(splice_black_leaf(node, parent), RbTree::Node(node, parent, Color::Black(), RbTree::Empty(), RbTree::Empty()));
        reveal(rb_root_black(RbTree::Node(node, parent, Color::Black, RbTree::Empty, RbTree::Empty)));
        rewrite(rb_root_black(RbTree::Node(node, parent, Color::Black, RbTree::Empty, RbTree::Empty)), (1 as int32));
        close();
    }

    ensures rb_parent_consistent(splice_black_leaf(node, parent), parent) == 1 by {
        reveal(splice_black_leaf(node, parent));
        rewrite(splice_black_leaf(node, parent), RbTree::Node(node, parent, Color::Black(), RbTree::Empty(), RbTree::Empty()));
        reveal(rb_parent_consistent(RbTree::Node(node, parent, Color::Black, RbTree::Empty, RbTree::Empty),
            parent));
        rewrite(rb_parent_consistent(RbTree::Node(node, parent, Color::Black, RbTree::Empty, RbTree::Empty),
            parent), ((if rb_parent_consistent(RbTree::Empty(), node) == 1 { (if rb_parent_consistent(RbTree::Empty(), node) == 1 { (if rb_node_is(parent, parent) == 1 { 1 } else { 0 }) } else { 0 }) } else { 0 }) as int32));
        reveal(rb_parent_consistent(RbTree::Empty, node));
        rewrite(rb_parent_consistent(RbTree::Empty, node), (1 as int32));
        reveal(rb_node_is(parent, parent));
        rewrite(rb_node_is(parent, parent), ((if parent == parent { 1 } else { 0 }) as int32));
        close();
    }
}

theorem immediate_successor(erased: struct rb_node*, successor: struct rb_node*, l: struct rb_node*, above:
    struct rb_node*) {
    ensures ctx_rb(rb_successor_context(successor, above, Color::Black, splice_black_leaf(l, erased),
        splice_black_leaf(successor, erased), Context::Top), Nat::Succ(Nat::Zero), Color::Black) == 1 by {
        apply(splice_black_leaf_facts(l, erased));
        apply(splice_black_leaf_facts(successor, erased));
        have black_height(splice_black_leaf(l, erased)) == black_height(splice_black_leaf(successor,
            erased)) by {
            rewrite(black_height(splice_black_leaf(l, erased)), Nat::Succ(Nat::Zero));
            rewrite(black_height(splice_black_leaf(successor, erased)), Nat::Succ(Nat::Zero));
            close();
        }
        apply(is_rb_black_node(erased, above, splice_black_leaf(l, erased), splice_black_leaf(successor,
            erased)));
        have ctx_rb(Context::Top, black_height(RbTree::Node(erased, above, Color::Black,
            splice_black_leaf(l, erased), splice_black_leaf(successor, erased))),
            rb_color(RbTree::Node(erased, above, Color::Black, splice_black_leaf(l, erased),
            splice_black_leaf(successor, erased)))) == 1 by {
            reveal(rb_color(RbTree::Node(erased, above, Color::Black, splice_black_leaf(l, erased),
                splice_black_leaf(successor, erased))));
            rewrite(rb_color(RbTree::Node(erased, above, Color::Black, splice_black_leaf(l, erased),
                splice_black_leaf(successor, erased))), Color::Black());
            reveal(ctx_rb(Context::Top, black_height(RbTree::Node(erased, above, Color::Black,
                splice_black_leaf(l, erased), splice_black_leaf(successor, erased))), Color::Black));
            rewrite(ctx_rb(Context::Top, black_height(RbTree::Node(erased, above, Color::Black,
                splice_black_leaf(l, erased), splice_black_leaf(successor, erased))), Color::Black), ((if color_black(Color::Black()) == 1 { 1 } else { 0 }) as int32));
            reveal(color_black(Color::Black));
            rewrite(color_black(Color::Black), (1 as int32));
            close();
        }
        apply(rb_node_is_reflexive(above));
        apply(rb_parent_consistent_node(erased, above, Color::Black, splice_black_leaf(l, erased),
            splice_black_leaf(successor, erased), above));
        apply(ctx_consistent_top_frame(RbTree::Node(erased, above, Color::Black, splice_black_leaf(l,
            erased), splice_black_leaf(successor, erased)), above));
        have rb_minimum(splice_black_leaf(successor, erased)) == RbMinimum::Found(successor, Color::Black,
            RbTree::Empty) by {
            reveal(splice_black_leaf(successor, erased));
            rewrite(splice_black_leaf(successor, erased), RbTree::Node(successor, erased, Color::Black(), RbTree::Empty(), RbTree::Empty()));
            reveal(rb_minimum(RbTree::Node(successor, erased, Color::Black, RbTree::Empty, RbTree::Empty)));
            rewrite(rb_minimum(RbTree::Node(successor, erased, Color::Black, RbTree::Empty, RbTree::Empty)), RbMinimum::Found(successor, Color::Black(), RbTree::Empty()));
            close();
        }
        apply(rb_erase_black_successor_splice(erased, successor, above, Color::Black,
            splice_black_leaf(l, erased), splice_black_leaf(successor, erased), Context::Top, above));
        close();
    }

    ensures rb_successor_context(successor, above, Color::Black, splice_black_leaf(l, erased),
        splice_black_leaf(successor, erased), Context::Top) == Context::Right(successor, above,
        Color::Black, rb_reparent(splice_black_leaf(l, erased), successor), Context::Top) by {
        reveal(rb_successor_context(successor, above, Color::Black, splice_black_leaf(l, erased),
            splice_black_leaf(successor, erased), Context::Top));
        rewrite(rb_successor_context(successor, above, Color::Black, splice_black_leaf(l, erased),
            splice_black_leaf(successor, erased), Context::Top), rb_min_context(rb_reparent(splice_black_leaf(successor, erased), successor), Context::Right(successor, above, Color::Black(), rb_reparent(splice_black_leaf(l, erased), successor), Context::Top())));
        reveal(splice_black_leaf(successor, erased));
        rewrite(splice_black_leaf(successor, erased), RbTree::Node(successor, erased, Color::Black(), RbTree::Empty(), RbTree::Empty()));
        reveal(rb_reparent(RbTree::Node(successor, erased, Color::Black, RbTree::Empty, RbTree::Empty),
            successor));
        rewrite(rb_reparent(RbTree::Node(successor, erased, Color::Black, RbTree::Empty, RbTree::Empty),
            successor), RbTree::Node(successor, successor, Color::Black(), RbTree::Empty(), RbTree::Empty()));
        reveal(rb_min_context(RbTree::Node(successor, successor, Color::Black, RbTree::Empty,
            RbTree::Empty), Context::Right(successor, above, Color::Black, rb_reparent(splice_black_leaf(l,
            erased), successor), Context::Top)));
        rewrite(rb_min_context(RbTree::Node(successor, successor, Color::Black, RbTree::Empty,
            RbTree::Empty), Context::Right(successor, above, Color::Black, rb_reparent(splice_black_leaf(l,
            erased), successor), Context::Top)), Context::Right(successor, above, Color::Black(), rb_reparent(splice_black_leaf(l, erased), successor), Context::Top()));
        close();
    }
}

theorem deep_red_right_subtree(erased: struct rb_node*, successor: struct rb_node*, l: struct rb_node*,
    above: struct rb_node*, r: struct rb_node*, far: struct rb_node*) {
    ensures ctx_rb(rb_successor_context(successor, above, Color::Black, splice_black_leaf(l, erased),
        RbTree::Node(r, erased, Color::Red, splice_black_leaf(successor, r), splice_black_leaf(far, r)),
        Context::Top), Nat::Succ(Nat::Zero), Color::Black) == 1 by {
        apply(splice_black_leaf_facts(l, erased));
        apply(splice_black_leaf_facts(successor, r));
        apply(splice_black_leaf_facts(far, r));
        have black_height(splice_black_leaf(successor, r)) == black_height(splice_black_leaf(far, r));
        apply(is_rb_red_node(r, erased, splice_black_leaf(successor, r), splice_black_leaf(far, r)));
        apply(rb_node_is_reflexive(erased));
        apply(rb_parent_consistent_node(r, erased, Color::Red,
            splice_black_leaf(successor, r), splice_black_leaf(far, r), erased));
        have black_height(splice_black_leaf(l, erased)) == black_height(RbTree::Node(r, erased, Color::Red,
            splice_black_leaf(successor, r), splice_black_leaf(far, r))) by {
            rewrite(black_height(splice_black_leaf(l, erased)), Nat::Succ(Nat::Zero));
            reveal(black_height(RbTree::Node(r, erased, Color::Red, splice_black_leaf(successor, r),
                splice_black_leaf(far, r))));
            rewrite(black_height(RbTree::Node(r, erased, Color::Red, splice_black_leaf(successor, r),
                splice_black_leaf(far, r))), black_height(splice_black_leaf(successor, r)));
            rewrite(black_height(splice_black_leaf(successor, r)), Nat::Succ(Nat::Zero));
            close();
        }
        apply(is_rb_black_node(erased, above, splice_black_leaf(l, erased), RbTree::Node(r, erased,
            Color::Red, splice_black_leaf(successor, r), splice_black_leaf(far, r))));
        have ctx_rb(Context::Top, black_height(RbTree::Node(erased, above, Color::Black,
            splice_black_leaf(l, erased), RbTree::Node(r, erased, Color::Red, splice_black_leaf(successor,
            r), splice_black_leaf(far, r)))), rb_color(RbTree::Node(erased, above, Color::Black,
            splice_black_leaf(l, erased), RbTree::Node(r, erased, Color::Red, splice_black_leaf(successor,
            r), splice_black_leaf(far, r))))) == 1 by {
            reveal(rb_color(RbTree::Node(erased, above, Color::Black, splice_black_leaf(l, erased),
                RbTree::Node(r, erased, Color::Red, splice_black_leaf(successor, r), splice_black_leaf(far,
                r)))));
            rewrite(rb_color(RbTree::Node(erased, above, Color::Black, splice_black_leaf(l, erased),
                RbTree::Node(r, erased, Color::Red, splice_black_leaf(successor, r), splice_black_leaf(far,
                r)))), Color::Black());
            reveal(ctx_rb(Context::Top, black_height(RbTree::Node(erased, above, Color::Black,
                splice_black_leaf(l, erased), RbTree::Node(r, erased, Color::Red,
                splice_black_leaf(successor, r), splice_black_leaf(far, r)))), Color::Black));
            rewrite(ctx_rb(Context::Top, black_height(RbTree::Node(erased, above, Color::Black,
                splice_black_leaf(l, erased), RbTree::Node(r, erased, Color::Red,
                splice_black_leaf(successor, r), splice_black_leaf(far, r)))), Color::Black), ((if color_black(Color::Black()) == 1 { 1 } else { 0 }) as int32));
            reveal(color_black(Color::Black));
            rewrite(color_black(Color::Black), (1 as int32));
            close();
        }
        apply(rb_node_is_reflexive(above));
        apply(rb_parent_consistent_node(erased, above, Color::Black, splice_black_leaf(l, erased),
            RbTree::Node(r, erased, Color::Red, splice_black_leaf(successor, r), splice_black_leaf(far, r)),
            above));
        apply(ctx_consistent_top_frame(RbTree::Node(erased, above, Color::Black, splice_black_leaf(l,
            erased), RbTree::Node(r, erased, Color::Red, splice_black_leaf(successor, r),
            splice_black_leaf(far, r))), above));
        have rb_minimum(RbTree::Node(r, erased, Color::Red, splice_black_leaf(successor, r),
            splice_black_leaf(far, r))) == RbMinimum::Found(successor, Color::Black, RbTree::Empty) by {
            reveal(splice_black_leaf(successor, r));
            rewrite(splice_black_leaf(successor, r), RbTree::Node(successor, r, Color::Black(), RbTree::Empty(), RbTree::Empty()));
            reveal(rb_minimum(RbTree::Node(r, erased, Color::Red,
                RbTree::Node(successor, r, Color::Black, RbTree::Empty, RbTree::Empty),
                    splice_black_leaf(far, r))));
            rewrite(rb_minimum(RbTree::Node(r, erased, Color::Red,
                RbTree::Node(successor, r, Color::Black, RbTree::Empty, RbTree::Empty),
                    splice_black_leaf(far, r))), rb_minimum(RbTree::Node(successor, r, Color::Black(), RbTree::Empty(), RbTree::Empty())));
            reveal(rb_minimum(RbTree::Node(successor, r, Color::Black, RbTree::Empty, RbTree::Empty)));
            rewrite(rb_minimum(RbTree::Node(successor, r, Color::Black, RbTree::Empty, RbTree::Empty)), RbMinimum::Found(successor, Color::Black(), RbTree::Empty()));
            close();
        }
        apply(rb_erase_black_successor_splice(erased, successor, above, Color::Black,
            splice_black_leaf(l, erased), RbTree::Node(r, erased, Color::Red, splice_black_leaf(successor,
                r), splice_black_leaf(far, r)), Context::Top, above));
        close();
    }

    ensures rb_successor_context(successor, above, Color::Black, splice_black_leaf(l, erased),
        RbTree::Node(r, erased, Color::Red, splice_black_leaf(successor, r), splice_black_leaf(far, r)),
        Context::Top) == Context::Left(r, successor, Color::Red, splice_black_leaf(far, r),
        Context::Right(successor, above, Color::Black, rb_reparent(splice_black_leaf(l, erased), successor),
        Context::Top)) by {
        reveal(rb_successor_context(successor, above, Color::Black, splice_black_leaf(l, erased),
            RbTree::Node(r, erased, Color::Red, splice_black_leaf(successor, r), splice_black_leaf(far, r)),
            Context::Top));
        rewrite(rb_successor_context(successor, above, Color::Black, splice_black_leaf(l, erased),
            RbTree::Node(r, erased, Color::Red, splice_black_leaf(successor, r), splice_black_leaf(far, r)),
            Context::Top), rb_min_context(rb_reparent(RbTree::Node(r, erased, Color::Red(), splice_black_leaf(successor, r), splice_black_leaf(far, r)), successor), Context::Right(successor, above, Color::Black(), rb_reparent(splice_black_leaf(l, erased), successor), Context::Top())));
        reveal(rb_reparent(RbTree::Node(r, erased, Color::Red, splice_black_leaf(successor, r),
            splice_black_leaf(far, r)), successor));
        rewrite(rb_reparent(RbTree::Node(r, erased, Color::Red, splice_black_leaf(successor, r),
            splice_black_leaf(far, r)), successor), RbTree::Node(r, successor, Color::Red(), splice_black_leaf(successor, r), splice_black_leaf(far, r)));
        reveal(splice_black_leaf(successor, r));
        rewrite(splice_black_leaf(successor, r), RbTree::Node(successor, r, Color::Black(), RbTree::Empty(), RbTree::Empty()));
        reveal(rb_min_context(RbTree::Node(r, successor, Color::Red,
            RbTree::Node(successor, r, Color::Black, RbTree::Empty, RbTree::Empty), splice_black_leaf(far,
                r)), Context::Right(successor, above, Color::Black, rb_reparent(splice_black_leaf(l,
                erased), successor), Context::Top)));
        rewrite(rb_min_context(RbTree::Node(r, successor, Color::Red,
            RbTree::Node(successor, r, Color::Black, RbTree::Empty, RbTree::Empty), splice_black_leaf(far,
                r)), Context::Right(successor, above, Color::Black, rb_reparent(splice_black_leaf(l,
                erased), successor), Context::Top)), rb_min_context(RbTree::Node(successor, r, Color::Black(), RbTree::Empty(), RbTree::Empty()), Context::Left(r, successor, Color::Red(), splice_black_leaf(far, r), Context::Right(successor, above, Color::Black(), rb_reparent(splice_black_leaf(l, erased), successor), Context::Top()))));
        reveal(rb_min_context(RbTree::Node(successor, r, Color::Black, RbTree::Empty, RbTree::Empty),
            Context::Left(r, successor, Color::Red, splice_black_leaf(far, r), Context::Right(successor,
            above, Color::Black, rb_reparent(splice_black_leaf(l, erased), successor), Context::Top))));
        rewrite(rb_min_context(RbTree::Node(successor, r, Color::Black, RbTree::Empty, RbTree::Empty),
            Context::Left(r, successor, Color::Red, splice_black_leaf(far, r), Context::Right(successor,
            above, Color::Black, rb_reparent(splice_black_leaf(l, erased), successor), Context::Top))), Context::Left(r, successor, Color::Red(), splice_black_leaf(far, r), Context::Right(successor, above, Color::Black(), rb_reparent(splice_black_leaf(l, erased), successor), Context::Top())));
        close();
    }
}

// The empty cursor has height zero, but the context needs one missing black.
theorem immediate_successor_rejects_zero_height(erased: struct rb_node*,
        successor: struct rb_node*, l: struct rb_node*, above: struct rb_node*) {
    ensures ctx_rb(rb_successor_context(successor, above, Color::Black,
        splice_black_leaf(l, erased), splice_black_leaf(successor, erased), Context::Top),
        Nat::Zero, Color::Black) == 0 by {
        apply(immediate_successor(erased, successor, l, above));
        apply(splice_black_leaf_facts(l, erased));
        apply(rb_reparent_preserves_black_height(splice_black_leaf(l, erased), successor));
        have not(black_height(rb_reparent(splice_black_leaf(l, erased), successor)) == Nat::Zero) by {
            rewrite(black_height(rb_reparent(splice_black_leaf(l, erased), successor)), black_height(splice_black_leaf(l, erased)));
            rewrite(black_height(splice_black_leaf(l, erased)), Nat::Succ(Nat::Zero));
            close();
        }
        apply(rb_reparent_preserves_is_rb(splice_black_leaf(l, erased), successor));
        have is_rb(rb_reparent(splice_black_leaf(l, erased), successor)) == 1;
        rewrite(rb_successor_context(successor, above, Color::Black,
                splice_black_leaf(l, erased), splice_black_leaf(successor, erased), Context::Top), Context::Right(successor, above, Color::Black,
                rb_reparent(splice_black_leaf(l, erased), successor), Context::Top));
        reveal(ctx_rb(Context::Right(successor, above, Color::Black,
            rb_reparent(splice_black_leaf(l, erased), successor), Context::Top), Nat::Zero, Color::Black));
        rewrite(ctx_rb(Context::Right(successor, above, Color::Black,
            rb_reparent(splice_black_leaf(l, erased), successor), Context::Top), Nat::Zero, Color::Black), ((if is_rb(rb_reparent(splice_black_leaf(l, erased), successor)) == 1 { (if black_height(rb_reparent(splice_black_leaf(l, erased), successor)) == Nat::Zero() { (if node_color_ok(Color::Black(), rb_color(rb_reparent(splice_black_leaf(l, erased), successor)), Color::Black()) == 1 { ctx_rb(Context::Top(), frame_black_height(Color::Black(), Nat::Zero()), Color::Black()) } else { 0 }) } else { 0 }) } else { 0 }) as int32));
        deduce(
            is_rb(rb_reparent(splice_black_leaf(l, erased), successor)) == 1,
            not(black_height(rb_reparent(splice_black_leaf(l, erased), successor)) == Nat::Zero)
        );
    }
}

// A red successor needs no black-deficit fixup; a successor with a child takes
// the separate child-recoloring branch. Neither satisfies the leaf theorem.
theorem other_successor_cases(successor: struct rb_node*, parent: struct rb_node*,
                              child: struct rb_node*) {
    ensures not(rb_minimum(RbTree::Node(successor, parent, Color::Red, RbTree::Empty, RbTree::Empty))
        == RbMinimum::Found(successor, Color::Black, RbTree::Empty)) by {
        reveal(rb_minimum(RbTree::Node(successor, parent, Color::Red, RbTree::Empty, RbTree::Empty)));
        rewrite(rb_minimum(RbTree::Node(successor, parent, Color::Red, RbTree::Empty, RbTree::Empty)), RbMinimum::Found(successor, Color::Red(), RbTree::Empty()));
        if RbMinimum::Found(successor, Color::Red, RbTree::Empty)
            == RbMinimum::Found(successor, Color::Black, RbTree::Empty) {
            have false by { close(); }
            close();
        } else {
            close();
        }
    }

    ensures not(rb_minimum(RbTree::Node(successor, parent, Color::Black, RbTree::Empty,
            RbTree::Node(child, successor, Color::Red, RbTree::Empty, RbTree::Empty)))
        == RbMinimum::Found(successor, Color::Black, RbTree::Empty)) by {
        reveal(rb_minimum(RbTree::Node(successor, parent, Color::Black, RbTree::Empty,
            RbTree::Node(child, successor, Color::Red, RbTree::Empty, RbTree::Empty))));
        rewrite(rb_minimum(RbTree::Node(successor, parent, Color::Black, RbTree::Empty,
            RbTree::Node(child, successor, Color::Red, RbTree::Empty, RbTree::Empty))), RbMinimum::Found(successor, Color::Black(), RbTree::Node(child, successor, Color::Red(), RbTree::Empty(), RbTree::Empty())));
        if RbMinimum::Found(successor, Color::Black,
            RbTree::Node(child, successor, Color::Red, RbTree::Empty, RbTree::Empty))
            == RbMinimum::Found(successor, Color::Black, RbTree::Empty) {
            have false by { close(); }
            close();
        } else {
            close();
        }
    }
}

function splice_red_leaf(node: struct rb_node*, parent: struct rb_node*) -> RbTree {
    RbTree::Node(node, parent, Color::Red, RbTree::Empty, RbTree::Empty)
}

theorem splice_red_leaf_facts(node: struct rb_node*, parent: struct rb_node*) {
    ensures is_rb(splice_red_leaf(node, parent)) == 1 by {
        reveal(splice_red_leaf(node, parent));
        rewrite(splice_red_leaf(node, parent), RbTree::Node(node, parent, Color::Red(), RbTree::Empty(), RbTree::Empty()));
        reveal(is_rb(RbTree::Node(node, parent, Color::Red, RbTree::Empty, RbTree::Empty)));
        rewrite(is_rb(RbTree::Node(node, parent, Color::Red, RbTree::Empty, RbTree::Empty)), ((if is_rb(RbTree::Empty()) == 1 { (if is_rb(RbTree::Empty()) == 1 { (if black_height(RbTree::Empty()) == black_height(RbTree::Empty()) { match Color::Red() { Color::Red() => (if rb_root_black(RbTree::Empty()) == 1 { rb_root_black(RbTree::Empty()) } else { 0 }), Color::Black() => 1 } } else { 0 }) } else { 0 }) } else { 0 }) as int32));
        reveal(is_rb(RbTree::Empty));
        rewrite(is_rb(RbTree::Empty), (1 as int32));
        reveal(rb_root_black(RbTree::Empty));
        rewrite(rb_root_black(RbTree::Empty), (1 as int32));
        close();
    }

    ensures black_height(splice_red_leaf(node, parent)) == Nat::Zero by {
        reveal(splice_red_leaf(node, parent));
        rewrite(splice_red_leaf(node, parent), RbTree::Node(node, parent, Color::Red(), RbTree::Empty(), RbTree::Empty()));
        reveal(black_height(RbTree::Node(node, parent, Color::Red, RbTree::Empty, RbTree::Empty)));
        rewrite(black_height(RbTree::Node(node, parent, Color::Red, RbTree::Empty, RbTree::Empty)), black_height(RbTree::Empty()));
        reveal(black_height(RbTree::Empty));
        rewrite(black_height(RbTree::Empty), Nat::Zero());
        close();
    }

    ensures rb_root_black(splice_red_leaf(node, parent)) == 0 by {
        reveal(splice_red_leaf(node, parent));
        rewrite(splice_red_leaf(node, parent), RbTree::Node(node, parent, Color::Red(), RbTree::Empty(), RbTree::Empty()));
        reveal(rb_root_black(RbTree::Node(node, parent, Color::Red, RbTree::Empty, RbTree::Empty)));
        rewrite(rb_root_black(RbTree::Node(node, parent, Color::Red, RbTree::Empty, RbTree::Empty)), (0 as int32));
        close();
    }

    ensures rb_parent_consistent(splice_red_leaf(node, parent), parent) == 1 by {
        reveal(splice_red_leaf(node, parent));
        rewrite(splice_red_leaf(node, parent), RbTree::Node(node, parent, Color::Red(), RbTree::Empty(), RbTree::Empty()));
        reveal(rb_parent_consistent(RbTree::Node(node, parent, Color::Red, RbTree::Empty, RbTree::Empty),
            parent));
        rewrite(rb_parent_consistent(RbTree::Node(node, parent, Color::Red, RbTree::Empty, RbTree::Empty),
            parent), ((if rb_parent_consistent(RbTree::Empty(), node) == 1 { (if rb_parent_consistent(RbTree::Empty(), node) == 1 { (if rb_node_is(parent, parent) == 1 { 1 } else { 0 }) } else { 0 }) } else { 0 }) as int32));
        reveal(rb_parent_consistent(RbTree::Empty, node));
        rewrite(rb_parent_consistent(RbTree::Empty, node), (1 as int32));
        reveal(rb_node_is(parent, parent));
        rewrite(rb_node_is(parent, parent), ((if parent == parent { 1 } else { 0 }) as int32));
        close();
    }
}

theorem immediate_red_successor(erased: struct rb_node*, successor: struct rb_node*, l: struct rb_node*,
    above: struct rb_node*) {
    ensures is_rb_root(plug(Context::Top, rb_successor_splice(successor, above, Color::Black,
        splice_red_leaf(l, erased), splice_red_leaf(successor, erased)))) == 1 by {
        apply(splice_red_leaf_facts(l, erased));
        apply(splice_red_leaf_facts(successor, erased));
        have black_height(splice_red_leaf(l, erased)) == black_height(splice_red_leaf(successor, erased)) by
            {
            rewrite(black_height(splice_red_leaf(l, erased)), Nat::Zero);
            rewrite(black_height(splice_red_leaf(successor, erased)), Nat::Zero);
            close();
        }
        apply(is_rb_black_node(erased, above, splice_red_leaf(l, erased), splice_red_leaf(successor,
            erased)));
        have ctx_rb(Context::Top, black_height(RbTree::Node(erased, above, Color::Black, splice_red_leaf(l,
            erased), splice_red_leaf(successor, erased))), rb_color(RbTree::Node(erased, above,
            Color::Black, splice_red_leaf(l, erased), splice_red_leaf(successor, erased)))) == 1 by {
            reveal(rb_color(RbTree::Node(erased, above, Color::Black, splice_red_leaf(l, erased),
                splice_red_leaf(successor, erased))));
            rewrite(rb_color(RbTree::Node(erased, above, Color::Black, splice_red_leaf(l, erased),
                splice_red_leaf(successor, erased))), Color::Black());
            reveal(ctx_rb(Context::Top, black_height(RbTree::Node(erased, above, Color::Black,
                splice_red_leaf(l, erased), splice_red_leaf(successor, erased))), Color::Black));
            rewrite(ctx_rb(Context::Top, black_height(RbTree::Node(erased, above, Color::Black,
                splice_red_leaf(l, erased), splice_red_leaf(successor, erased))), Color::Black), ((if color_black(Color::Black()) == 1 { 1 } else { 0 }) as int32));
            reveal(color_black(Color::Black));
            rewrite(color_black(Color::Black), (1 as int32));
            close();
        }
        apply(rb_node_is_reflexive(above));
        apply(rb_parent_consistent_node(erased, above, Color::Black, splice_red_leaf(l, erased),
            splice_red_leaf(successor, erased), above));
        apply(ctx_consistent_top_frame(RbTree::Node(erased, above, Color::Black, splice_red_leaf(l, erased),
            splice_red_leaf(successor, erased)), above));
        have rb_minimum(splice_red_leaf(successor, erased)) == RbMinimum::Found(successor, Color::Red,
            RbTree::Empty) by {
            reveal(splice_red_leaf(successor, erased));
            rewrite(splice_red_leaf(successor, erased), RbTree::Node(successor, erased, Color::Red(), RbTree::Empty(), RbTree::Empty()));
            reveal(rb_minimum(RbTree::Node(successor, erased, Color::Red, RbTree::Empty, RbTree::Empty)));
            rewrite(rb_minimum(RbTree::Node(successor, erased, Color::Red, RbTree::Empty, RbTree::Empty)), RbMinimum::Found(successor, Color::Red(), RbTree::Empty()));
            close();
        }
        apply(rb_erase_red_successor_splice(erased, successor, above, Color::Black, splice_red_leaf(l,
            erased), splice_red_leaf(successor, erased), Context::Top, above));
        close();
    }
}

theorem deep_red_successor(erased: struct rb_node*, successor: struct rb_node*, l: struct rb_node*, above:
    struct rb_node*, r: struct rb_node*) {
    ensures is_rb_root(plug(Context::Top, rb_successor_splice(successor, above, Color::Black,
        RbTree::Node(l, erased, Color::Black, RbTree::Empty, RbTree::Empty), RbTree::Node(r, erased,
        Color::Black, RbTree::Node(successor, r, Color::Red, RbTree::Empty, RbTree::Empty),
        RbTree::Empty)))) == 1 by {
        have is_rb(RbTree::Node(erased, above, Color::Black, RbTree::Node(l, erased, Color::Black,
            RbTree::Empty, RbTree::Empty), RbTree::Node(r, erased, Color::Black, RbTree::Node(successor, r,
            Color::Red, RbTree::Empty, RbTree::Empty), RbTree::Empty))) == 1 by {
            reveal(is_rb(RbTree::Node(erased, above, Color::Black, RbTree::Node(l, erased, Color::Black,
                RbTree::Empty, RbTree::Empty), RbTree::Node(r, erased, Color::Black, RbTree::Node(successor,
                r, Color::Red, RbTree::Empty, RbTree::Empty), RbTree::Empty))));
            rewrite(is_rb(RbTree::Node(erased, above, Color::Black, RbTree::Node(l, erased, Color::Black,
                RbTree::Empty, RbTree::Empty), RbTree::Node(r, erased, Color::Black, RbTree::Node(successor,
                r, Color::Red, RbTree::Empty, RbTree::Empty), RbTree::Empty))), ((if is_rb(RbTree::Node(l, erased, Color::Black(), RbTree::Empty(), RbTree::Empty())) == 1 { (if is_rb(RbTree::Node(r, erased, Color::Black(), RbTree::Node(successor, r, Color::Red(), RbTree::Empty(), RbTree::Empty()), RbTree::Empty())) == 1 { (if black_height(RbTree::Node(l, erased, Color::Black(), RbTree::Empty(), RbTree::Empty())) == black_height(RbTree::Node(r, erased, Color::Black(), RbTree::Node(successor, r, Color::Red(), RbTree::Empty(), RbTree::Empty()), RbTree::Empty())) { match Color::Black() { Color::Red() => (if rb_root_black(RbTree::Node(l, erased, Color::Black(), RbTree::Empty(), RbTree::Empty())) == 1 { rb_root_black(RbTree::Node(r, erased, Color::Black(), RbTree::Node(successor, r, Color::Red(), RbTree::Empty(), RbTree::Empty()), RbTree::Empty())) } else { 0 }), Color::Black() => 1 } } else { 0 }) } else { 0 }) } else { 0 }) as int32));
            reveal(black_height(RbTree::Node(erased, above, Color::Black, RbTree::Node(l, erased,
                Color::Black, RbTree::Empty, RbTree::Empty), RbTree::Node(r, erased, Color::Black,
                RbTree::Node(successor, r, Color::Red, RbTree::Empty, RbTree::Empty), RbTree::Empty))));
            reveal(rb_root_black(RbTree::Node(erased, above, Color::Black, RbTree::Node(l, erased,
                Color::Black, RbTree::Empty, RbTree::Empty), RbTree::Node(r, erased, Color::Black,
                RbTree::Node(successor, r, Color::Red, RbTree::Empty, RbTree::Empty), RbTree::Empty))));
            reveal(is_rb(RbTree::Node(r, erased, Color::Black, RbTree::Node(successor, r, Color::Red,
                RbTree::Empty, RbTree::Empty), RbTree::Empty)));
            rewrite(is_rb(RbTree::Node(r, erased, Color::Black, RbTree::Node(successor, r, Color::Red,
                RbTree::Empty, RbTree::Empty), RbTree::Empty)), ((if is_rb(RbTree::Node(successor, r, Color::Red(), RbTree::Empty(), RbTree::Empty())) == 1 { (if is_rb(RbTree::Empty()) == 1 { (if black_height(RbTree::Node(successor, r, Color::Red(), RbTree::Empty(), RbTree::Empty())) == black_height(RbTree::Empty()) { match Color::Black() { Color::Red() => (if rb_root_black(RbTree::Node(successor, r, Color::Red(), RbTree::Empty(), RbTree::Empty())) == 1 { rb_root_black(RbTree::Empty()) } else { 0 }), Color::Black() => 1 } } else { 0 }) } else { 0 }) } else { 0 }) as int32));
            reveal(black_height(RbTree::Node(r, erased, Color::Black, RbTree::Node(successor, r, Color::Red,
                RbTree::Empty, RbTree::Empty), RbTree::Empty)));
            rewrite(black_height(RbTree::Node(r, erased, Color::Black, RbTree::Node(successor, r, Color::Red,
                RbTree::Empty, RbTree::Empty), RbTree::Empty)), Nat::Succ(black_height(RbTree::Node(successor, r, Color::Red(), RbTree::Empty(), RbTree::Empty()))));
            reveal(rb_root_black(RbTree::Node(r, erased, Color::Black, RbTree::Node(successor, r,
                Color::Red, RbTree::Empty, RbTree::Empty), RbTree::Empty)));
            reveal(is_rb(RbTree::Node(l, erased, Color::Black, RbTree::Empty, RbTree::Empty)));
            rewrite(is_rb(RbTree::Node(l, erased, Color::Black, RbTree::Empty, RbTree::Empty)), ((if is_rb(RbTree::Empty()) == 1 { (if is_rb(RbTree::Empty()) == 1 { (if black_height(RbTree::Empty()) == black_height(RbTree::Empty()) { match Color::Black() { Color::Red() => (if rb_root_black(RbTree::Empty()) == 1 { rb_root_black(RbTree::Empty()) } else { 0 }), Color::Black() => 1 } } else { 0 }) } else { 0 }) } else { 0 }) as int32));
            reveal(black_height(RbTree::Node(l, erased, Color::Black, RbTree::Empty, RbTree::Empty)));
            rewrite(black_height(RbTree::Node(l, erased, Color::Black, RbTree::Empty, RbTree::Empty)), Nat::Succ(black_height(RbTree::Empty())));
            reveal(rb_root_black(RbTree::Node(l, erased, Color::Black, RbTree::Empty, RbTree::Empty)));
            reveal(is_rb(RbTree::Node(successor, r, Color::Red, RbTree::Empty, RbTree::Empty)));
            rewrite(is_rb(RbTree::Node(successor, r, Color::Red, RbTree::Empty, RbTree::Empty)), ((if is_rb(RbTree::Empty()) == 1 { (if is_rb(RbTree::Empty()) == 1 { (if black_height(RbTree::Empty()) == black_height(RbTree::Empty()) { match Color::Red() { Color::Red() => (if rb_root_black(RbTree::Empty()) == 1 { rb_root_black(RbTree::Empty()) } else { 0 }), Color::Black() => 1 } } else { 0 }) } else { 0 }) } else { 0 }) as int32));
            reveal(black_height(RbTree::Node(successor, r, Color::Red, RbTree::Empty, RbTree::Empty)));
            rewrite(black_height(RbTree::Node(successor, r, Color::Red, RbTree::Empty, RbTree::Empty)), black_height(RbTree::Empty()));
            reveal(rb_root_black(RbTree::Node(successor, r, Color::Red, RbTree::Empty, RbTree::Empty)));
            reveal(is_rb(RbTree::Empty));
            rewrite(is_rb(RbTree::Empty), (1 as int32));
            reveal(black_height(RbTree::Empty));
            reveal(rb_root_black(RbTree::Empty));
            rewrite(rb_root_black(RbTree::Empty), (1 as int32));
            close();
        }
        have rb_parent_consistent(RbTree::Node(erased, above, Color::Black, RbTree::Node(l, erased,
            Color::Black, RbTree::Empty, RbTree::Empty), RbTree::Node(r, erased, Color::Black,
            RbTree::Node(successor, r, Color::Red, RbTree::Empty, RbTree::Empty), RbTree::Empty)), above) ==
        1 by {
            reveal(rb_parent_consistent(RbTree::Node(erased, above, Color::Black, RbTree::Node(l, erased,
                Color::Black, RbTree::Empty, RbTree::Empty), RbTree::Node(r, erased, Color::Black,
                RbTree::Node(successor, r, Color::Red, RbTree::Empty, RbTree::Empty), RbTree::Empty)),
                above));
            rewrite(rb_parent_consistent(RbTree::Node(erased, above, Color::Black, RbTree::Node(l, erased,
                Color::Black, RbTree::Empty, RbTree::Empty), RbTree::Node(r, erased, Color::Black,
                RbTree::Node(successor, r, Color::Red, RbTree::Empty, RbTree::Empty), RbTree::Empty)),
                above), ((if rb_parent_consistent(RbTree::Node(l, erased, Color::Black(), RbTree::Empty(), RbTree::Empty()), erased) == 1 { (if rb_parent_consistent(RbTree::Node(r, erased, Color::Black(), RbTree::Node(successor, r, Color::Red(), RbTree::Empty(), RbTree::Empty()), RbTree::Empty()), erased) == 1 { (if rb_node_is(above, above) == 1 { 1 } else { 0 }) } else { 0 }) } else { 0 }) as int32));
            reveal(rb_parent_consistent(RbTree::Node(r, erased, Color::Black, RbTree::Node(successor, r,
                Color::Red, RbTree::Empty, RbTree::Empty), RbTree::Empty), erased));
            rewrite(rb_parent_consistent(RbTree::Node(r, erased, Color::Black, RbTree::Node(successor, r,
                Color::Red, RbTree::Empty, RbTree::Empty), RbTree::Empty), erased), ((if rb_parent_consistent(RbTree::Node(successor, r, Color::Red(), RbTree::Empty(), RbTree::Empty()), r) == 1 { (if rb_parent_consistent(RbTree::Empty(), r) == 1 { (if rb_node_is(erased, erased) == 1 { 1 } else { 0 }) } else { 0 }) } else { 0 }) as int32));
            reveal(rb_parent_consistent(RbTree::Node(l, erased, Color::Black, RbTree::Empty, RbTree::Empty),
                erased));
            rewrite(rb_parent_consistent(RbTree::Node(l, erased, Color::Black, RbTree::Empty, RbTree::Empty),
                erased), ((if rb_parent_consistent(RbTree::Empty(), l) == 1 { (if rb_parent_consistent(RbTree::Empty(), l) == 1 { (if rb_node_is(erased, erased) == 1 { 1 } else { 0 }) } else { 0 }) } else { 0 }) as int32));
            reveal(rb_parent_consistent(RbTree::Node(successor, r, Color::Red, RbTree::Empty,
                RbTree::Empty), r));
            rewrite(rb_parent_consistent(RbTree::Node(successor, r, Color::Red, RbTree::Empty,
                RbTree::Empty), r), ((if rb_parent_consistent(RbTree::Empty(), successor) == 1 { (if rb_parent_consistent(RbTree::Empty(), successor) == 1 { (if rb_node_is(r, r) == 1 { 1 } else { 0 }) } else { 0 }) } else { 0 }) as int32));
            reveal(rb_parent_consistent(RbTree::Empty, r));
            rewrite(rb_parent_consistent(RbTree::Empty, r), (1 as int32));
            reveal(rb_parent_consistent(RbTree::Empty, l));
            rewrite(rb_parent_consistent(RbTree::Empty, l), (1 as int32));
            reveal(rb_parent_consistent(RbTree::Empty, successor));
            rewrite(rb_parent_consistent(RbTree::Empty, successor), (1 as int32));
            reveal(rb_node_is(r, r));
            rewrite(rb_node_is(r, r), ((if r == r { 1 } else { 0 }) as int32));
            reveal(rb_node_is(erased, erased));
            rewrite(rb_node_is(erased, erased), ((if erased == erased { 1 } else { 0 }) as int32));
            reveal(rb_node_is(above, above));
            rewrite(rb_node_is(above, above), ((if above == above { 1 } else { 0 }) as int32));
            close();
        }
        apply(ctx_consistent_top_frame(RbTree::Node(erased, above, Color::Black, RbTree::Node(l, erased,
            Color::Black, RbTree::Empty, RbTree::Empty), RbTree::Node(r, erased, Color::Black,
            RbTree::Node(successor, r, Color::Red, RbTree::Empty, RbTree::Empty), RbTree::Empty)), above));
        have ctx_rb(Context::Top, black_height(RbTree::Node(erased, above, Color::Black, RbTree::Node(l,
            erased, Color::Black, RbTree::Empty, RbTree::Empty), RbTree::Node(r, erased, Color::Black,
            RbTree::Node(successor, r, Color::Red, RbTree::Empty, RbTree::Empty), RbTree::Empty))),
            rb_color(RbTree::Node(erased, above, Color::Black, RbTree::Node(l, erased, Color::Black,
            RbTree::Empty, RbTree::Empty), RbTree::Node(r, erased, Color::Black, RbTree::Node(successor, r,
            Color::Red, RbTree::Empty, RbTree::Empty), RbTree::Empty)))) == 1 by
        {
            reveal(ctx_rb(Context::Top, black_height(RbTree::Node(erased, above, Color::Black,
                RbTree::Node(l, erased, Color::Black, RbTree::Empty, RbTree::Empty), RbTree::Node(r, erased,
                Color::Black, RbTree::Node(successor, r, Color::Red, RbTree::Empty, RbTree::Empty),
                RbTree::Empty))), rb_color(RbTree::Node(erased, above, Color::Black, RbTree::Node(l, erased,
                Color::Black, RbTree::Empty, RbTree::Empty), RbTree::Node(r, erased, Color::Black,
                RbTree::Node(successor, r, Color::Red, RbTree::Empty, RbTree::Empty), RbTree::Empty)))));
            rewrite(ctx_rb(Context::Top, black_height(RbTree::Node(erased, above, Color::Black,
                RbTree::Node(l, erased, Color::Black, RbTree::Empty, RbTree::Empty), RbTree::Node(r, erased,
                Color::Black, RbTree::Node(successor, r, Color::Red, RbTree::Empty, RbTree::Empty),
                RbTree::Empty))), rb_color(RbTree::Node(erased, above, Color::Black, RbTree::Node(l, erased,
                Color::Black, RbTree::Empty, RbTree::Empty), RbTree::Node(r, erased, Color::Black,
                RbTree::Node(successor, r, Color::Red, RbTree::Empty, RbTree::Empty), RbTree::Empty)))), ((if color_black(rb_color(RbTree::Node(erased, above, Color::Black(), RbTree::Node(l, erased, Color::Black(), RbTree::Empty(), RbTree::Empty()), RbTree::Node(r, erased, Color::Black(), RbTree::Node(successor, r, Color::Red(), RbTree::Empty(), RbTree::Empty()), RbTree::Empty())))) == 1 { 1 } else { 0 }) as int32));
            reveal(rb_color(RbTree::Node(erased, above, Color::Black, RbTree::Node(l, erased, Color::Black,
                RbTree::Empty, RbTree::Empty), RbTree::Node(r, erased, Color::Black, RbTree::Node(successor,
                r, Color::Red, RbTree::Empty, RbTree::Empty), RbTree::Empty))));
            rewrite(rb_color(RbTree::Node(erased, above, Color::Black, RbTree::Node(l, erased, Color::Black,
                RbTree::Empty, RbTree::Empty), RbTree::Node(r, erased, Color::Black, RbTree::Node(successor,
                r, Color::Red, RbTree::Empty, RbTree::Empty), RbTree::Empty))), Color::Black());
            reveal(color_black(Color::Black));
            rewrite(color_black(Color::Black), (1 as int32)); close();
        }
        have rb_minimum(RbTree::Node(r, erased, Color::Black, RbTree::Node(successor, r, Color::Red,
            RbTree::Empty, RbTree::Empty), RbTree::Empty)) == RbMinimum::Found(successor, Color::Red,
            RbTree::Empty) by {
            reveal(rb_minimum(RbTree::Node(r, erased, Color::Black, RbTree::Node(successor, r, Color::Red,
                RbTree::Empty, RbTree::Empty), RbTree::Empty)));
            rewrite(rb_minimum(RbTree::Node(r, erased, Color::Black, RbTree::Node(successor, r, Color::Red,
                RbTree::Empty, RbTree::Empty), RbTree::Empty)), rb_minimum(RbTree::Node(successor, r, Color::Red(), RbTree::Empty(), RbTree::Empty())));
            reveal(rb_minimum(RbTree::Node(successor, r, Color::Red, RbTree::Empty, RbTree::Empty)));
            rewrite(rb_minimum(RbTree::Node(successor, r, Color::Red, RbTree::Empty, RbTree::Empty)), RbMinimum::Found(successor, Color::Red(), RbTree::Empty()));
                close();
        }
        apply(rb_erase_red_successor_splice(erased, successor, above, Color::Black, RbTree::Node(l, erased,
            Color::Black, RbTree::Empty, RbTree::Empty), RbTree::Node(r, erased, Color::Black,
            RbTree::Node(successor, r, Color::Red, RbTree::Empty, RbTree::Empty), RbTree::Empty),
            Context::Top, above));
        close();
    }
}
