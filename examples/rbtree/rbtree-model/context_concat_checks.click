// Red boundary, exact height/color matching, and whole-root blackness checks.
import "rbtree_model.click";

theorem red_boundary_fragment() {
    ensures ctx_rb_between(Context::Top, Nat::Zero, Color::Red,
        Nat::Zero, Color::Red) == 1 by {
        apply(ctx_rb_between_top(Nat::Zero, Color::Red));
        close();
    }

    ensures ctx_rb(Context::Top, Nat::Zero, Color::Red) == 0 by {
        reveal(ctx_rb(Context::Top, Nat::Zero, Color::Red));
        rewrite(ctx_rb(Context::Top, Nat::Zero, Color::Red), ((if color_black(Color::Red()) == 1 { 1 } else { 0 }) as int32));
        reveal(color_black(Color::Red));
        rewrite(color_black(Color::Red), (0 as int32));
        close();
    }

    ensures ctx_rb_between(Context::Top, Nat::Zero, Color::Red,
        Nat::Succ(Nat::Zero), Color::Red) == 0 by {
        reveal(ctx_rb_between(Context::Top, Nat::Zero, Color::Red,
            Nat::Succ(Nat::Zero), Color::Red));
        rewrite(ctx_rb_between(Context::Top, Nat::Zero, Color::Red,
            Nat::Succ(Nat::Zero), Color::Red), ((if Nat::Zero() == Nat::Succ(Nat::Zero()) { (if Color::Red() == Color::Red() { 1 } else { 0 }) } else { 0 }) as int32));
        close();
    }

    ensures ctx_rb_between(Context::Top, Nat::Zero, Color::Red,
        Nat::Zero, Color::Black) == 0 by {
        reveal(ctx_rb_between(Context::Top, Nat::Zero, Color::Red,
            Nat::Zero, Color::Black));
        rewrite(ctx_rb_between(Context::Top, Nat::Zero, Color::Red,
            Nat::Zero, Color::Black), ((if Nat::Zero() == Nat::Zero() { (if Color::Red() == Color::Black() { 1 } else { 0 }) } else { 0 }) as int32));
        close();
    }
}

theorem red_boundary_under_black_parent(id: struct rb_node*, parent: struct rb_node*) {
    ensures ctx_rb(ctx_concat(Context::Top,
        Context::Left(id, parent, Color::Black, RbTree::Empty, Context::Top)),
        Nat::Zero, Color::Red) == 1 by {
        have ctx_rb(Context::Left(id, parent, Color::Black, RbTree::Empty, Context::Top),
            Nat::Zero, Color::Red) == 1 by {
            reveal(ctx_rb(Context::Left(id, parent, Color::Black,
                RbTree::Empty, Context::Top), Nat::Zero, Color::Red));
            rewrite(ctx_rb(Context::Left(id, parent, Color::Black,
                RbTree::Empty, Context::Top), Nat::Zero, Color::Red), ((if is_rb(RbTree::Empty()) == 1 { (if Nat::Zero() == black_height(RbTree::Empty()) { (if node_color_ok(Color::Black(), Color::Red(), rb_color(RbTree::Empty())) == 1 { ctx_rb(Context::Top(), frame_black_height(Color::Black(), Nat::Zero()), Color::Black()) } else { 0 }) } else { 0 }) } else { 0 }) as int32));
            reveal(is_rb(RbTree::Empty));
            rewrite(is_rb(RbTree::Empty), (1 as int32));
            reveal(black_height(RbTree::Empty));
            rewrite(black_height(RbTree::Empty), Nat::Zero());
            reveal(rb_color(RbTree::Empty));
            rewrite(rb_color(RbTree::Empty), Color::Black());
            reveal(node_color_ok(Color::Black, Color::Red, Color::Black));
            rewrite(node_color_ok(Color::Black, Color::Red, Color::Black), (1 as int32));
            reveal(frame_black_height(Color::Black, Nat::Zero));
            rewrite(frame_black_height(Color::Black, Nat::Zero), Nat::Succ(Nat::Zero()));
            reveal(ctx_rb(Context::Top, Nat::Succ(Nat::Zero), Color::Black));
            rewrite(ctx_rb(Context::Top, Nat::Succ(Nat::Zero), Color::Black), ((if color_black(Color::Black()) == 1 { 1 } else { 0 }) as int32));
            reveal(color_black(Color::Black));
            rewrite(color_black(Color::Black), (1 as int32));
            close();
        }
        apply(ctx_rb_between_top(Nat::Zero, Color::Red));
        apply(ctx_rb_concat(Context::Top,
            Context::Left(id, parent, Color::Black, RbTree::Empty, Context::Top),
            Nat::Zero, Color::Red, Nat::Zero, Color::Red));
        close();
    }
}

theorem red_spine_under_black_parent(id: struct rb_node*, parent: struct rb_node*,
                                     above: struct rb_node*) {
    ensures ctx_rb(ctx_concat(
        Context::Left(id, parent, Color::Red, RbTree::Empty, Context::Top),
        Context::Right(parent, above, Color::Black, RbTree::Empty, Context::Top)),
        Nat::Zero, Color::Black) == 1 by {
        have ctx_rb_between(
            Context::Left(id, parent, Color::Red, RbTree::Empty, Context::Top),
            Nat::Zero, Color::Black, Nat::Zero, Color::Red) == 1 by {
            reveal(ctx_rb_between(
                Context::Left(id, parent, Color::Red, RbTree::Empty, Context::Top),
                Nat::Zero, Color::Black, Nat::Zero, Color::Red));
            rewrite(ctx_rb_between(
                Context::Left(id, parent, Color::Red, RbTree::Empty, Context::Top),
                Nat::Zero, Color::Black, Nat::Zero, Color::Red), ((if is_rb(RbTree::Empty()) == 1 { (if Nat::Zero() == black_height(RbTree::Empty()) { (if node_color_ok(Color::Red(), Color::Black(), rb_color(RbTree::Empty())) == 1 { ctx_rb_between(Context::Top(), frame_black_height(Color::Red(), Nat::Zero()), Color::Red(), Nat::Zero(), Color::Red()) } else { 0 }) } else { 0 }) } else { 0 }) as int32));
            reveal(is_rb(RbTree::Empty));
            rewrite(is_rb(RbTree::Empty), (1 as int32));
            reveal(black_height(RbTree::Empty));
            rewrite(black_height(RbTree::Empty), Nat::Zero());
            reveal(rb_color(RbTree::Empty));
            rewrite(rb_color(RbTree::Empty), Color::Black());
            reveal(node_color_ok(Color::Red, Color::Black, Color::Black));
            rewrite(node_color_ok(Color::Red, Color::Black, Color::Black), ((if color_black(Color::Black()) == 1 { (if color_black(Color::Black()) == 1 { 1 } else { 0 }) } else { 0 }) as int32));
            reveal(color_black(Color::Black));
            rewrite(color_black(Color::Black), (1 as int32));
            reveal(frame_black_height(Color::Red, Nat::Zero));
            rewrite(frame_black_height(Color::Red, Nat::Zero), Nat::Zero());
            reveal(ctx_rb_between(Context::Top, Nat::Zero, Color::Red,
                Nat::Zero, Color::Red));
            rewrite(ctx_rb_between(Context::Top, Nat::Zero, Color::Red,
                Nat::Zero, Color::Red), ((if Nat::Zero() == Nat::Zero() { (if Color::Red() == Color::Red() { 1 } else { 0 }) } else { 0 }) as int32));
            close();
        }
        have ctx_rb(Context::Right(parent, above, Color::Black,
            RbTree::Empty, Context::Top), Nat::Zero, Color::Red) == 1 by {
            reveal(ctx_rb(Context::Right(parent, above, Color::Black,
                RbTree::Empty, Context::Top), Nat::Zero, Color::Red));
            rewrite(ctx_rb(Context::Right(parent, above, Color::Black,
                RbTree::Empty, Context::Top), Nat::Zero, Color::Red), ((if is_rb(RbTree::Empty()) == 1 { (if black_height(RbTree::Empty()) == Nat::Zero() { (if node_color_ok(Color::Black(), rb_color(RbTree::Empty()), Color::Red()) == 1 { ctx_rb(Context::Top(), frame_black_height(Color::Black(), Nat::Zero()), Color::Black()) } else { 0 }) } else { 0 }) } else { 0 }) as int32));
            reveal(is_rb(RbTree::Empty));
            rewrite(is_rb(RbTree::Empty), (1 as int32));
            reveal(black_height(RbTree::Empty));
            rewrite(black_height(RbTree::Empty), Nat::Zero());
            reveal(rb_color(RbTree::Empty));
            rewrite(rb_color(RbTree::Empty), Color::Black());
            reveal(node_color_ok(Color::Black, Color::Black, Color::Red));
            rewrite(node_color_ok(Color::Black, Color::Black, Color::Red), (1 as int32));
            reveal(frame_black_height(Color::Black, Nat::Zero));
            rewrite(frame_black_height(Color::Black, Nat::Zero), Nat::Succ(Nat::Zero()));
            reveal(ctx_rb(Context::Top, Nat::Succ(Nat::Zero), Color::Black));
            rewrite(ctx_rb(Context::Top, Nat::Succ(Nat::Zero), Color::Black), ((if color_black(Color::Black()) == 1 { 1 } else { 0 }) as int32));
            reveal(color_black(Color::Black));
            rewrite(color_black(Color::Black), (1 as int32));
            close();
        }
        apply(ctx_rb_concat(
            Context::Left(id, parent, Color::Red, RbTree::Empty, Context::Top),
            Context::Right(parent, above, Color::Black, RbTree::Empty, Context::Top),
            Nat::Zero, Color::Black, Nat::Zero, Color::Red));
        close();
    }
}
