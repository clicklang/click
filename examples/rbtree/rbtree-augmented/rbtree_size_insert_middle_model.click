// A nonempty black middle leaf moves from the parent to the grandparent.
// This module proves the model relation; the C composition is not complete.
verifying "rbtree_size_compute.c";
verifying "rbtree_size_copy.c";
import "rbtree_size_model.click";

function sized_context_middle_before(g: struct rb_node*, p: struct rb_node*, m: struct rb_node*, n: struct rb_node*, above: struct rb_node*, nv: int32, pv: int32, gv: int32, left: SizedTree, right: SizedTree) -> SizedTree {
    SizedTree::Node(g, above, Color::Black, gv,
        SizedTree::Node(p, g, Color::Red, pv,
            SizedTree::Node(n, p, Color::Red, nv, left, right), SizedTree::Node(m, p, Color::Black, 1, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty)
}

function sized_context_middle_after(g: struct rb_node*, p: struct rb_node*, m: struct rb_node*, n: struct rb_node*, above: struct rb_node*, left: SizedTree, right: SizedTree) -> RbTree {
    RbTree::Node(p, above, Color::Black,
        RbTree::Node(n, p, Color::Red, sized_shape(left), sized_shape(right)),
        RbTree::Node(g, p, Color::Red, RbTree::Node(m, g, Color::Black, RbTree::Empty, RbTree::Empty), RbTree::Empty))
}

// The rotation preserves every identity and its in-order position.
theorem sized_context_middle_rotation_preserves_inorder(g: struct rb_node*, p: struct rb_node*, m: struct rb_node*,
        node: struct rb_node*, above: struct rb_node*, nv: int32, pv: int32, gv: int32,
        left: SizedTree, right: SizedTree) {
    ensures rb_inorder(sized_context_middle_after(g, p, m, node, above, left, right))
        == rb_inorder(sized_shape(sized_context_middle_before(g, p, m, node, above, nv, pv, gv, left, right))) by {
        reveal(sized_context_middle_before(g, p, m, node, above, nv, pv, gv, left, right));
        rewrite(sized_context_middle_before(g, p, m, node, above, nv, pv, gv, left, right), SizedTree::Node(g, above, Color::Black(), gv, SizedTree::Node(p, g, Color::Red(), pv, SizedTree::Node(node, p, Color::Red(), nv, left, right), SizedTree::Node(m, p, Color::Black(), 1, SizedTree::Empty(), SizedTree::Empty())), SizedTree::Empty()));
        reveal(sized_shape(SizedTree::Node(g, above, Color::Black, gv, SizedTree::Node(p, g, Color::Red, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(m, p, Color::Black, 1, SizedTree::Empty, SizedTree::Empty)), SizedTree::Empty)));
        rewrite(sized_shape(SizedTree::Node(g, above, Color::Black(), gv, SizedTree::Node(p, g, Color::Red(), pv, SizedTree::Node(node, p, Color::Red(), nv, left, right), SizedTree::Node(m, p, Color::Black(), 1, SizedTree::Empty(), SizedTree::Empty())), SizedTree::Empty())), RbTree::Node(g, above, Color::Black(), sized_shape(SizedTree::Node(p, g, Color::Red(), pv, SizedTree::Node(node, p, Color::Red(), nv, left, right), SizedTree::Node(m, p, Color::Black(), 1, SizedTree::Empty(), SizedTree::Empty()))), sized_shape(SizedTree::Empty())));
        reveal(sized_shape(SizedTree::Node(p, g, Color::Red, pv, SizedTree::Node(node, p, Color::Red, nv, left, right), SizedTree::Node(m, p, Color::Black, 1, SizedTree::Empty, SizedTree::Empty))));
        rewrite(sized_shape(SizedTree::Node(p, g, Color::Red(), pv, SizedTree::Node(node, p, Color::Red(), nv, left, right), SizedTree::Node(m, p, Color::Black(), 1, SizedTree::Empty(), SizedTree::Empty()))), RbTree::Node(p, g, Color::Red(), sized_shape(SizedTree::Node(node, p, Color::Red(), nv, left, right)), sized_shape(SizedTree::Node(m, p, Color::Black(), 1, SizedTree::Empty(), SizedTree::Empty()))));
        reveal(sized_shape(SizedTree::Node(node, p, Color::Red, nv, left, right)));
        rewrite(sized_shape(SizedTree::Node(node, p, Color::Red(), nv, left, right)), RbTree::Node(node, p, Color::Red(), sized_shape(left), sized_shape(right)));
        reveal(sized_shape(SizedTree::Node(m, p, Color::Black, 1, SizedTree::Empty, SizedTree::Empty)));
        rewrite(sized_shape(SizedTree::Node(m, p, Color::Black(), 1, SizedTree::Empty(), SizedTree::Empty())), RbTree::Node(m, p, Color::Black(), sized_shape(SizedTree::Empty()), sized_shape(SizedTree::Empty())));
        reveal(sized_shape(SizedTree::Empty));
        rewrite(sized_shape(SizedTree::Empty()), RbTree::Empty());
        reveal(sized_context_middle_after(g, p, m, node, above, left, right));
        rewrite(sized_context_middle_after(g, p, m, node, above, left, right), RbTree::Node(p, above, Color::Black(), RbTree::Node(node, p, Color::Red(), sized_shape(left), sized_shape(right)), RbTree::Node(g, p, Color::Red(), RbTree::Node(m, g, Color::Black(), RbTree::Empty(), RbTree::Empty()), RbTree::Empty())));
        reveal(rb_inorder(RbTree::Node(g, above, Color::Black, RbTree::Node(p, g, Color::Red, RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right)), RbTree::Node(m, p, Color::Black, RbTree::Empty, RbTree::Empty)), RbTree::Empty)));
        rewrite(rb_inorder(RbTree::Node(g, above, Color::Black(), RbTree::Node(p, g, Color::Red(), RbTree::Node(node, p, Color::Red(), sized_shape(left), sized_shape(right)), RbTree::Node(m, p, Color::Black(), RbTree::Empty(), RbTree::Empty())), RbTree::Empty())), click::list::append(rb_inorder(RbTree::Node(p, g, Color::Red(), RbTree::Node(node, p, Color::Red(), sized_shape(left), sized_shape(right)), RbTree::Node(m, p, Color::Black(), RbTree::Empty(), RbTree::Empty()))), List<struct rb_node*>::Cons(g, rb_inorder(RbTree::Empty()))));
        reveal(rb_inorder(RbTree::Node(p, g, Color::Red, RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right)), RbTree::Node(m, p, Color::Black, RbTree::Empty, RbTree::Empty))));
        rewrite(rb_inorder(RbTree::Node(p, g, Color::Red(), RbTree::Node(node, p, Color::Red(), sized_shape(left), sized_shape(right)), RbTree::Node(m, p, Color::Black(), RbTree::Empty(), RbTree::Empty()))), click::list::append(rb_inorder(RbTree::Node(node, p, Color::Red(), sized_shape(left), sized_shape(right))), List<struct rb_node*>::Cons(p, rb_inorder(RbTree::Node(m, p, Color::Black(), RbTree::Empty(), RbTree::Empty())))));
        reveal(rb_inorder(RbTree::Node(p, above, Color::Black, RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right)), RbTree::Node(g, p, Color::Red, RbTree::Node(m, g, Color::Black, RbTree::Empty, RbTree::Empty), RbTree::Empty))));
        rewrite(rb_inorder(RbTree::Node(p, above, Color::Black(), RbTree::Node(node, p, Color::Red(), sized_shape(left), sized_shape(right)), RbTree::Node(g, p, Color::Red(), RbTree::Node(m, g, Color::Black(), RbTree::Empty(), RbTree::Empty()), RbTree::Empty()))), click::list::append(rb_inorder(RbTree::Node(node, p, Color::Red(), sized_shape(left), sized_shape(right))), List<struct rb_node*>::Cons(p, rb_inorder(RbTree::Node(g, p, Color::Red(), RbTree::Node(m, g, Color::Black(), RbTree::Empty(), RbTree::Empty()), RbTree::Empty())))));
        reveal(rb_inorder(RbTree::Node(g, p, Color::Red, RbTree::Node(m, g, Color::Black, RbTree::Empty, RbTree::Empty), RbTree::Empty)));
        rewrite(rb_inorder(RbTree::Node(g, p, Color::Red(), RbTree::Node(m, g, Color::Black(), RbTree::Empty(), RbTree::Empty()), RbTree::Empty())), click::list::append(rb_inorder(RbTree::Node(m, g, Color::Black(), RbTree::Empty(), RbTree::Empty())), List<struct rb_node*>::Cons(g, rb_inorder(RbTree::Empty()))));
        reveal(rb_inorder(RbTree::Empty));
        rewrite(rb_inorder(RbTree::Empty()), List<struct rb_node*>::Nil());
        reveal(rb_inorder(RbTree::Node(m, p, Color::Black, RbTree::Empty, RbTree::Empty)));
        rewrite(rb_inorder(RbTree::Node(m, p, Color::Black(), RbTree::Empty(), RbTree::Empty())), click::list::append(rb_inorder(RbTree::Empty()), List<struct rb_node*>::Cons(m, rb_inorder(RbTree::Empty()))));
        reveal(rb_inorder(RbTree::Node(m, g, Color::Black, RbTree::Empty, RbTree::Empty)));
        rewrite(rb_inorder(RbTree::Node(m, g, Color::Black(), RbTree::Empty(), RbTree::Empty())), click::list::append(rb_inorder(RbTree::Empty()), List<struct rb_node*>::Cons(m, rb_inorder(RbTree::Empty()))));
        rewrite(rb_inorder(RbTree::Empty), List::Nil);
        reveal(list::append(List::Nil, List::Cons(m, List::Nil)));
        reveal(list::append(List::Cons(m, List::Nil), List::Cons(g, List::Nil)));
        reveal(list::append(List::Nil, List::Cons(g, List::Nil)));
        apply(list::append_associative(rb_inorder(RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right))), List::Cons(p, List::Cons(m, List::Nil)), List::Cons(g, List::Nil)));
        rewrite(list::append(list::append(rb_inorder(RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right))), List::Cons(p, List::Cons(m, List::Nil))), List::Cons(g, List::Nil)), list::append(rb_inorder(RbTree::Node(node, p, Color::Red, sized_shape(left), sized_shape(right))), list::append(List::Cons(p, List::Cons(m, List::Nil)), List::Cons(g, List::Nil))));
        reveal(list::append(List::Cons(p, List::Cons(m, List::Nil)), List::Cons(g, List::Nil)));
        reveal(list::append(List::Cons(m, List::Nil), List::Cons(g, List::Nil)));
        reveal(list::append(List::Nil, List::Cons(g, List::Nil)));
        close();
    }
}
