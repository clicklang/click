verifying "modeled_binary_tree.c";

spec enum HeapTree {
    Empty,
    Node(struct tree_node*, int, HeapTree, HeapTree),
}

resource tree_at(p: struct tree_node*) {
    field model: HeapTree;
    match model {
        HeapTree::Empty => { fact p == 0; },
        HeapTree::Node(identity, value, left_model, right_model) => {
            owns *p;
            owns left: tree_at(p->left);
            owns right: tree_at(p->right);
            fact p != 0;
            fact p == identity;
            fact p->value == value;
            fact left.model == left_model;
            fact right.model == right_model;
        },
    }
}

spec enum Context {
    Top,
    Left(struct tree_node*, int, HeapTree, Context),
    Right(struct tree_node*, int, HeapTree, Context),
}

resource ctx_at(child: struct tree_node*) {
    field model: Context;
    match model {
        Context::Top => { },
        Context::Left(parent, value, sibling_model, up_model) => {
            owns parent->value;
            owns parent->left;
            owns parent->right;
            owns sibling: tree_at(parent->right);
            owns up: ctx_at(parent);
            fact parent != 0;
            fact parent->left == child;
            fact parent->value == value;
            fact sibling.model == sibling_model;
            fact up.model == up_model;
        },
        Context::Right(parent, value, sibling_model, up_model) => {
            owns parent->value;
            owns parent->left;
            owns parent->right;
            owns sibling: tree_at(parent->left);
            owns up: ctx_at(parent);
            fact parent != 0;
            fact parent->right == child;
            fact parent->value == value;
            fact sibling.model == sibling_model;
            fact up.model == up_model;
        },
    }
}

function plug(ctx: Context, sub: HeapTree) -> HeapTree
    decreases ctx
{
    match ctx {
        Context::Top => sub,
        Context::Left(parent, value, sibling_model, up_model) =>
            plug(up_model, HeapTree::Node(parent, value, sub, sibling_model)),
        Context::Right(parent, value, sibling_model, up_model) =>
            plug(up_model, HeapTree::Node(parent, value, sibling_model, sub)),
    }
}

theorem plug_top_frame(sub: HeapTree) {
    ensures plug(Context::Top, sub) == sub by {
        reveal(plug(Context::Top, sub));
        close();
    }
}

theorem plug_left_frame(parent: struct tree_node*, value: int, sibling: HeapTree,
                        up: Context, sub: HeapTree) {
    ensures plug(Context::Left(parent, value, sibling, up), sub)
        == plug(up, HeapTree::Node(parent, value, sub, sibling)) by {
        reveal(plug(Context::Left(parent, value, sibling, up), sub));
        close();
    }
}

theorem plug_right_frame(parent: struct tree_node*, value: int, sibling: HeapTree,
                         up: Context, sub: HeapTree) {
    ensures plug(Context::Right(parent, value, sibling, up), sub)
        == plug(up, HeapTree::Node(parent, value, sibling, sub)) by {
        reveal(plug(Context::Right(parent, value, sibling, up), sub));
        close();
    }
}

void tree_node_init(struct tree_node* node, int value,
                    struct tree_node* left, struct tree_node* right) {
    consumes *node;
    consumes l: tree_at(left);
    consumes r: tree_at(right);
    requires node != 0;
    produces root: tree_at(node);
    ensures root.model == HeapTree::Node(node, value, old(l.model), old(r.model));
} by {
    step_until(function.exit);
    let root = fold(tree_at(node), {
        model: HeapTree::Node(node, value, l.model, r.model),
        left: l, right: r
    });
    close();
}

function heap_right(tree: HeapTree) -> HeapTree {
    match tree {
        HeapTree::Empty => HeapTree::Empty,
        HeapTree::Node(node, value, left, right) => right,
    }
}

function heap_left(tree: HeapTree) -> HeapTree {
    match tree {
        HeapTree::Empty => HeapTree::Empty,
        HeapTree::Node(node, value, left, right) => left,
    }
}

function heap_rotate_left(tree: HeapTree) -> HeapTree {
    match tree {
        HeapTree::Empty => HeapTree::Empty,
        HeapTree::Node(node, value, left, right) => match right {
            HeapTree::Empty => tree,
            HeapTree::Node(pivot_node, pivot_value, middle, far_right) =>
                HeapTree::Node(pivot_node, pivot_value,
                    HeapTree::Node(node, value, left, middle), far_right),
        },
    }
}

function heap_rotate_right(tree: HeapTree) -> HeapTree {
    match tree {
        HeapTree::Empty => HeapTree::Empty,
        HeapTree::Node(node, value, left, right) => match left {
            HeapTree::Empty => tree,
            HeapTree::Node(pivot_node, pivot_value, far_left, middle) =>
                HeapTree::Node(pivot_node, pivot_value, far_left,
                    HeapTree::Node(node, value, middle, right)),
        },
    }
}

function heap_inorder(tree: HeapTree) -> List<struct tree_node*>
    decreases tree
{
    match tree {
        HeapTree::Empty => List::Nil,
        HeapTree::Node(node, value, left, right) =>
            list::append(heap_inorder(left), List::Cons(node, heap_inorder(right))),
    }
}

function heap_addresses(tree: HeapTree) -> List<uint64>
    decreases tree
{
    match tree {
        HeapTree::Empty => List::Nil,
        HeapTree::Node(node, value, left, right) =>
            list::append(heap_addresses(left), List::Cons(address(node), heap_addresses(right))),
    }
}

function heap_member(tree: HeapTree, target: struct tree_node*) -> Bool
    decreases tree
{
    match tree {
        HeapTree::Empty => false,
        HeapTree::Node(node, value, left, right) =>
            if address(node) == address(target) {
                true
            } else {
                if heap_member(left, target) {
                    true
                } else {
                    heap_member(right, target)
                }
            },
    }
}

theorem heap_member_check_order(node: uint64, target: uint64, left: Bool, right: Bool) {
    let check_left: Bool = if left { true } else { right };
    let check_node: Bool = if node == target { true } else { right };
    let node_first: Bool = if node == target { true } else { check_left };
    let left_first: Bool = if left { true } else { check_node };
    ensures node_first == left_first by {
        if node == target {
            have node_first == true by close();
            have check_node == true by close();
            rewrite(node_first, true);
            rewrite(left_first, if left { true } else { check_node });
            rewrite(check_node, true);
            if left {
                close();
            } else {
                close();
            }
        } else {
            have node_first == check_left by close();
            have check_node == right by close();
            rewrite(node_first, check_left);
            rewrite(left_first, if left { true } else { check_node });
            rewrite(check_node, right);
            close();
        }
    }
}

theorem heap_member_is_address_membership(tree: HeapTree, target: struct tree_node*) {
    ensures heap_member(tree, target) == list::contains(heap_addresses(tree), address(target)) by {
        let ih = induct(tree);
        match tree {
            HeapTree::Empty => {
                reveal(heap_member(HeapTree::Empty, target));
                rewrite(heap_member(HeapTree::Empty(), target), false);
                reveal(heap_addresses(HeapTree::Empty));
                rewrite(heap_addresses(HeapTree::Empty()), List<uint64>::Nil());
                reveal(list::contains(List<uint64>::Nil, address(target)));
                close();
            }
            HeapTree::Node(node, value, left, right) => {
                apply(ih(left));
                apply(ih(right));
                reveal(heap_member(HeapTree::Node(node, value, left, right), target));
                rewrite(heap_member(HeapTree::Node(node, value, left, right), target), (if address(node) == address(target) { true } else { (if heap_member(left, target) == true { true } else { heap_member(right, target) }) }));
                reveal(heap_addresses(HeapTree::Node(node, value, left, right)));
                rewrite(heap_addresses(HeapTree::Node(node, value, left, right)), click::list::append(heap_addresses(left), List<uint64>::Cons(address(node), heap_addresses(right))));
                apply(list::contains_append(heap_addresses(left),
                    List::Cons(address(node), heap_addresses(right)), address(target)));
                rewrite(list::contains(list::append(heap_addresses(left),
                    List::Cons(address(node), heap_addresses(right))), address(target)), if list::contains(heap_addresses(left), address(target)) {
                        true
                    } else {
                        list::contains(List::Cons(address(node), heap_addresses(right)), address(target))
                    });
                apply(list::contains_cons(address(node), heap_addresses(right), address(target)));
                rewrite(list::contains(List::Cons(address(node), heap_addresses(right)), address(target)), if address(node) == address(target) {
                        true
                    } else {
                        list::contains(heap_addresses(right), address(target))
                    });
                rewrite(heap_member(left, target), list::contains(heap_addresses(left), address(target)));
                rewrite(heap_member(right, target), list::contains(heap_addresses(right), address(target)));
                apply(heap_member_check_order(address(node), address(target),
                    list::contains(heap_addresses(left), address(target)),
                    list::contains(heap_addresses(right), address(target))));
                close();
            }
        }
    }
}

theorem heap_rotate_left_node_preserves_inorder(node: struct tree_node*, value: int,
                                               left: HeapTree, right: HeapTree) {
    ensures heap_inorder(heap_rotate_left(HeapTree::Node(node, value, left, right)))
        == heap_inorder(HeapTree::Node(node, value, left, right)) by {
        let ih = induct(right);
        match right {
            HeapTree::Empty => {
                reveal(heap_rotate_left(HeapTree::Node(node, value, left, HeapTree::Empty)));
                rewrite(heap_rotate_left(HeapTree::Node(node, value, left, HeapTree::Empty())), HeapTree::Node(node, value, left, HeapTree::Empty()));
                close();
            }
            HeapTree::Node(pivot, pivot_value, middle, far_right) => {
                reveal(heap_rotate_left(HeapTree::Node(node, value, left,
                    HeapTree::Node(pivot, pivot_value, middle, far_right))));
                rewrite(heap_rotate_left(HeapTree::Node(node, value, left, HeapTree::Node(pivot, pivot_value, middle, far_right))), HeapTree::Node(pivot, pivot_value, HeapTree::Node(node, value, left, middle), far_right));
                reveal(heap_inorder(HeapTree::Node(pivot, pivot_value,
                    HeapTree::Node(node, value, left, middle), far_right)));
                rewrite(heap_inorder(HeapTree::Node(pivot, pivot_value, HeapTree::Node(node, value, left, middle), far_right)), click::list::append(heap_inorder(HeapTree::Node(node, value, left, middle)), List<struct tree_node*>::Cons(pivot, heap_inorder(far_right))));
                reveal(heap_inorder(HeapTree::Node(node, value, left,
                    HeapTree::Node(pivot, pivot_value, middle, far_right))));
                rewrite(heap_inorder(HeapTree::Node(node, value, left, HeapTree::Node(pivot, pivot_value, middle, far_right))), click::list::append(heap_inorder(left), List<struct tree_node*>::Cons(node, heap_inorder(HeapTree::Node(pivot, pivot_value, middle, far_right)))));
                reveal(heap_inorder(HeapTree::Node(node, value, left, middle)));
                rewrite(heap_inorder(HeapTree::Node(node, value, left, middle)), click::list::append(heap_inorder(left), List<struct tree_node*>::Cons(node, heap_inorder(middle))));
                reveal(heap_inorder(HeapTree::Node(pivot, pivot_value, middle, far_right)));
                rewrite(heap_inorder(HeapTree::Node(pivot, pivot_value, middle, far_right)), click::list::append(heap_inorder(middle), List<struct tree_node*>::Cons(pivot, heap_inorder(far_right))));
                apply(list::append_associative(heap_inorder(left),
                    List::Cons(node, heap_inorder(middle)),
                    List::Cons(pivot, heap_inorder(far_right))));
                rewrite(list::append(list::append(heap_inorder(left),
                    List::Cons(node, heap_inorder(middle))),
                    List::Cons(pivot, heap_inorder(far_right))), list::append(heap_inorder(left),
                        list::append(List::Cons(node, heap_inorder(middle)),
                            List::Cons(pivot, heap_inorder(far_right)))));
                reveal(list::append(List::Cons(node, heap_inorder(middle)),
                    List::Cons(pivot, heap_inorder(far_right))));
                close();
            }
        }
    }
}

theorem heap_rotate_left_preserves_inorder(tree: HeapTree) {
    ensures heap_inorder(heap_rotate_left(tree)) == heap_inorder(tree) by {
        let ih = induct(tree);
        match tree {
            HeapTree::Empty => {
                reveal(heap_rotate_left(HeapTree::Empty));
                rewrite(heap_rotate_left(HeapTree::Empty()), HeapTree::Empty());
                close();
            }
            HeapTree::Node(node, value, left, right) => {
                apply(heap_rotate_left_node_preserves_inorder(node, value, left, right));
                close();
            }
        }
    }
}

theorem heap_rotate_right_node_preserves_inorder(node: struct tree_node*, value: int,
                                                 left: HeapTree, right: HeapTree) {
    ensures heap_inorder(heap_rotate_right(HeapTree::Node(node, value, left, right)))
        == heap_inorder(HeapTree::Node(node, value, left, right)) by {
        let ih = induct(left);
        match left {
            HeapTree::Empty => {
                reveal(heap_rotate_right(HeapTree::Node(node, value, HeapTree::Empty, right)));
                rewrite(heap_rotate_right(HeapTree::Node(node, value, HeapTree::Empty(), right)), HeapTree::Node(node, value, HeapTree::Empty(), right));
                close();
            }
            HeapTree::Node(pivot, pivot_value, far_left, middle) => {
                reveal(heap_rotate_right(HeapTree::Node(node, value,
                    HeapTree::Node(pivot, pivot_value, far_left, middle), right)));
                rewrite(heap_rotate_right(HeapTree::Node(node, value, HeapTree::Node(pivot, pivot_value, far_left, middle), right)), HeapTree::Node(pivot, pivot_value, far_left, HeapTree::Node(node, value, middle, right)));
                reveal(heap_inorder(HeapTree::Node(pivot, pivot_value, far_left,
                    HeapTree::Node(node, value, middle, right))));
                rewrite(heap_inorder(HeapTree::Node(pivot, pivot_value, far_left, HeapTree::Node(node, value, middle, right))), click::list::append(heap_inorder(far_left), List<struct tree_node*>::Cons(pivot, heap_inorder(HeapTree::Node(node, value, middle, right)))));
                reveal(heap_inorder(HeapTree::Node(node, value,
                    HeapTree::Node(pivot, pivot_value, far_left, middle), right)));
                rewrite(heap_inorder(HeapTree::Node(node, value, HeapTree::Node(pivot, pivot_value, far_left, middle), right)), click::list::append(heap_inorder(HeapTree::Node(pivot, pivot_value, far_left, middle)), List<struct tree_node*>::Cons(node, heap_inorder(right))));
                reveal(heap_inorder(HeapTree::Node(node, value, middle, right)));
                rewrite(heap_inorder(HeapTree::Node(node, value, middle, right)), click::list::append(heap_inorder(middle), List<struct tree_node*>::Cons(node, heap_inorder(right))));
                reveal(heap_inorder(HeapTree::Node(pivot, pivot_value, far_left, middle)));
                rewrite(heap_inorder(HeapTree::Node(pivot, pivot_value, far_left, middle)), click::list::append(heap_inorder(far_left), List<struct tree_node*>::Cons(pivot, heap_inorder(middle))));
                apply(list::append_associative(heap_inorder(far_left),
                    List::Cons(pivot, heap_inorder(middle)),
                    List::Cons(node, heap_inorder(right))));
                rewrite(list::append(list::append(heap_inorder(far_left),
                    List::Cons(pivot, heap_inorder(middle))),
                    List::Cons(node, heap_inorder(right))), list::append(heap_inorder(far_left),
                        list::append(List::Cons(pivot, heap_inorder(middle)),
                            List::Cons(node, heap_inorder(right)))));
                reveal(list::append(List::Cons(pivot, heap_inorder(middle)),
                    List::Cons(node, heap_inorder(right))));
                close();
            }
        }
    }
}

theorem heap_rotate_right_preserves_inorder(tree: HeapTree) {
    ensures heap_inorder(heap_rotate_right(tree)) == heap_inorder(tree) by {
        let ih = induct(tree);
        match tree {
            HeapTree::Empty => {
                reveal(heap_rotate_right(HeapTree::Empty));
                rewrite(heap_rotate_right(HeapTree::Empty()), HeapTree::Empty());
                close();
            }
            HeapTree::Node(node, value, left, right) => {
                apply(heap_rotate_right_node_preserves_inorder(node, value, left, right));
                close();
            }
        }
    }
}

theorem plug_inorder_transport(ctx: Context, a: HeapTree, b: HeapTree) {
    requires heap_inorder(a) == heap_inorder(b);
    ensures heap_inorder(plug(ctx, a)) == heap_inorder(plug(ctx, b)) by {
        let ih = induct(ctx);
        match ctx {
            Context::Top => {
                reveal(plug(Context::Top, a));
                rewrite(plug(Context::Top(), a), a);
                reveal(plug(Context::Top, b));
                rewrite(plug(Context::Top(), b), b);
                close();
            }
            Context::Left(parent, value, sibling, up) => {
                have heap_inorder(HeapTree::Node(parent, value, a, sibling))
                    == heap_inorder(HeapTree::Node(parent, value, b, sibling)) by {
                    reveal(heap_inorder(HeapTree::Node(parent, value, a, sibling)));
                    rewrite(heap_inorder(HeapTree::Node(parent, value, a, sibling)), click::list::append(heap_inorder(a), List<struct tree_node*>::Cons(parent, heap_inorder(sibling))));
                    reveal(heap_inorder(HeapTree::Node(parent, value, b, sibling)));
                    rewrite(heap_inorder(HeapTree::Node(parent, value, b, sibling)), click::list::append(heap_inorder(b), List<struct tree_node*>::Cons(parent, heap_inorder(sibling))));
                    rewrite(heap_inorder(a), heap_inorder(b));
                    close();
                }
                apply(ih(up, HeapTree::Node(parent, value, a, sibling),
                         HeapTree::Node(parent, value, b, sibling)));
                reveal(plug(Context::Left(parent, value, sibling, up), a));
                rewrite(plug(Context::Left(parent, value, sibling, up), a), plug(up, HeapTree::Node(parent, value, a, sibling)));
                reveal(plug(Context::Left(parent, value, sibling, up), b));
                rewrite(plug(Context::Left(parent, value, sibling, up), b), plug(up, HeapTree::Node(parent, value, b, sibling)));
                close();
            }
            Context::Right(parent, value, sibling, up) => {
                have heap_inorder(HeapTree::Node(parent, value, sibling, a))
                    == heap_inorder(HeapTree::Node(parent, value, sibling, b)) by {
                    reveal(heap_inorder(HeapTree::Node(parent, value, sibling, a)));
                    rewrite(heap_inorder(HeapTree::Node(parent, value, sibling, a)), click::list::append(heap_inorder(sibling), List<struct tree_node*>::Cons(parent, heap_inorder(a))));
                    reveal(heap_inorder(HeapTree::Node(parent, value, sibling, b)));
                    rewrite(heap_inorder(HeapTree::Node(parent, value, sibling, b)), click::list::append(heap_inorder(sibling), List<struct tree_node*>::Cons(parent, heap_inorder(b))));
                    rewrite(heap_inorder(a), heap_inorder(b));
                    close();
                }
                apply(ih(up, HeapTree::Node(parent, value, sibling, a),
                         HeapTree::Node(parent, value, sibling, b)));
                reveal(plug(Context::Right(parent, value, sibling, up), a));
                rewrite(plug(Context::Right(parent, value, sibling, up), a), plug(up, HeapTree::Node(parent, value, sibling, a)));
                reveal(plug(Context::Right(parent, value, sibling, up), b));
                rewrite(plug(Context::Right(parent, value, sibling, up), b), plug(up, HeapTree::Node(parent, value, sibling, b)));
                close();
            }
        }
    }
}

struct tree_node* tree_rotate_left(struct tree_node* root) {
    consumes t: tree_at(root);
    requires t.model != HeapTree::Empty;
    requires heap_right(t.model) != HeapTree::Empty;
    produces rotated: tree_at(result);
    ensures rotated.model == heap_rotate_left(old(t.model));
    ensures heap_inorder(rotated.model) == heap_inorder(old(t.model));
} by {
    match t.model {
        HeapTree::Empty => { close(); },
        HeapTree::Node(node, value, left_model, right_model) => {
            have heap_right(t.model) == right_model;
            have right_model != HeapTree::Empty;
            match right_model {
                HeapTree::Empty => { close(); },
                HeapTree::Node(pivot_node, pivot_value, middle_model, far_right_model) => {
                    let { left: left, right: r } = unfold(t);
                    let { left: m, right: right } = unfold(r);
                    step_until(function.exit);
                    let lower = fold(tree_at(root), {
                        model: HeapTree::Node(node, value, left_model, middle_model),
                        right: m,
                        left: left
                    });
                    let rotated = fold(tree_at(result), {
                        model: HeapTree::Node(pivot_node, pivot_value,
                            HeapTree::Node(node, value, left_model, middle_model), far_right_model),
                        left: lower,
                        right: right
                    });
                    apply(heap_rotate_left_preserves_inorder(old(t.model)));
                    have rotated.model == heap_rotate_left(old(t.model)) by {
                        rewrite(old(t.model), HeapTree::Node(node, value, left_model, right_model));
                        rewrite(right_model, HeapTree::Node(pivot_node, pivot_value, middle_model, far_right_model));
                        reveal(heap_rotate_left(HeapTree::Node(node, value, left_model,
                            HeapTree::Node(pivot_node, pivot_value, middle_model, far_right_model))));
                        rewrite(heap_rotate_left(HeapTree::Node(node, value, left_model, HeapTree::Node(pivot_node, pivot_value, middle_model, far_right_model))), HeapTree::Node(pivot_node, pivot_value, HeapTree::Node(node, value, left_model, middle_model), far_right_model));
                        close();
                    }
                },
            }
        },
    }
}

struct tree_node* tree_rotate_right(struct tree_node* root) {
    consumes t: tree_at(root);
    requires t.model != HeapTree::Empty;
    requires heap_left(t.model) != HeapTree::Empty;
    produces rotated: tree_at(result);
    ensures rotated.model == heap_rotate_right(old(t.model));
    ensures heap_inorder(rotated.model) == heap_inorder(old(t.model));
} by {
    match t.model {
        HeapTree::Empty => { close(); },
        HeapTree::Node(node, value, left_model, right_model) => {
            have heap_left(t.model) == left_model;
            have left_model != HeapTree::Empty;
            match left_model {
                HeapTree::Empty => { close(); },
                HeapTree::Node(pivot_node, pivot_value, far_left_model, middle_model) => {
                    let { left: l, right: right } = unfold(t);
                    let { left: left, right: m } = unfold(l);
                    step_until(function.exit);
                    let lower = fold(tree_at(root), {
                        model: HeapTree::Node(node, value, middle_model, right_model),
                        left: m,
                        right: right
                    });
                    let rotated = fold(tree_at(result), {
                        model: HeapTree::Node(pivot_node, pivot_value, far_left_model,
                            HeapTree::Node(node, value, middle_model, right_model)),
                        right: lower,
                        left: left
                    });
                    apply(heap_rotate_right_preserves_inorder(old(t.model)));
                    have rotated.model == heap_rotate_right(old(t.model)) by {
                        rewrite(old(t.model), HeapTree::Node(node, value, left_model, right_model));
                        rewrite(left_model, HeapTree::Node(pivot_node, pivot_value, far_left_model, middle_model));
                        reveal(heap_rotate_right(HeapTree::Node(node, value,
                            HeapTree::Node(pivot_node, pivot_value, far_left_model, middle_model), right_model)));
                        rewrite(heap_rotate_right(HeapTree::Node(node, value, HeapTree::Node(pivot_node, pivot_value, far_left_model, middle_model), right_model)), HeapTree::Node(pivot_node, pivot_value, far_left_model, HeapTree::Node(node, value, middle_model, right_model)));
                        close();
                    }
                },
            }
        },
    }
}

// The search compares `target` with every node it reaches, so each must be the
// same pointer as `target` or be at another address.
function heap_comparable(tree: HeapTree, target: struct tree_node*) -> Bool
    decreases tree
{
    match tree {
        HeapTree::Empty => true,
        HeapTree::Node(node, value, left, right) =>
            if node == target {
                if heap_comparable(left, target) { heap_comparable(right, target) } else { false }
            } else {
                if address(node) == address(target) { false } else {
                    if heap_comparable(left, target) { heap_comparable(right, target) } else { false }
                }
            },
    }
}

theorem heap_comparable_parts(node: struct tree_node*, value: int32, left: HeapTree, right: HeapTree, target: struct tree_node*) {
    requires heap_comparable(HeapTree::Node(node, value, left, right), target);
    ensures node == target or address(node) != address(target) by {
        reveal(heap_comparable(HeapTree::Node(node, value, left, right), target));
        if node == target {
            if heap_comparable(left, target) { close(); } else { have heap_comparable(HeapTree::Node(node, value, left, right), target) == false by { rewrite(heap_comparable(HeapTree::Node(node, value, left, right), target), if node == target { if heap_comparable(left, target) { heap_comparable(right, target) } else { false } } else { if address(node) == address(target) { false } else { if heap_comparable(left, target) { heap_comparable(right, target) } else { false } } }); close(); } close(); }
        } else {
            if address(node) == address(target) { have heap_comparable(HeapTree::Node(node, value, left, right), target) == false by { rewrite(heap_comparable(HeapTree::Node(node, value, left, right), target), if node == target { if heap_comparable(left, target) { heap_comparable(right, target) } else { false } } else { if address(node) == address(target) { false } else { if heap_comparable(left, target) { heap_comparable(right, target) } else { false } } }); close(); } close(); } else {
                if heap_comparable(left, target) { close(); } else { have heap_comparable(HeapTree::Node(node, value, left, right), target) == false by { rewrite(heap_comparable(HeapTree::Node(node, value, left, right), target), if node == target { if heap_comparable(left, target) { heap_comparable(right, target) } else { false } } else { if address(node) == address(target) { false } else { if heap_comparable(left, target) { heap_comparable(right, target) } else { false } } }); close(); } close(); }
            }
        }
    }
    ensures heap_comparable(left, target) by {
        reveal(heap_comparable(HeapTree::Node(node, value, left, right), target));
        if node == target {
            if heap_comparable(left, target) { close(); } else { have heap_comparable(HeapTree::Node(node, value, left, right), target) == false by { rewrite(heap_comparable(HeapTree::Node(node, value, left, right), target), if node == target { if heap_comparable(left, target) { heap_comparable(right, target) } else { false } } else { if address(node) == address(target) { false } else { if heap_comparable(left, target) { heap_comparable(right, target) } else { false } } }); close(); } close(); }
        } else {
            if address(node) == address(target) { have heap_comparable(HeapTree::Node(node, value, left, right), target) == false by { rewrite(heap_comparable(HeapTree::Node(node, value, left, right), target), if node == target { if heap_comparable(left, target) { heap_comparable(right, target) } else { false } } else { if address(node) == address(target) { false } else { if heap_comparable(left, target) { heap_comparable(right, target) } else { false } } }); close(); } close(); } else {
                if heap_comparable(left, target) { close(); } else { have heap_comparable(HeapTree::Node(node, value, left, right), target) == false by { rewrite(heap_comparable(HeapTree::Node(node, value, left, right), target), if node == target { if heap_comparable(left, target) { heap_comparable(right, target) } else { false } } else { if address(node) == address(target) { false } else { if heap_comparable(left, target) { heap_comparable(right, target) } else { false } } }); close(); } close(); }
            }
        }
    }
    ensures heap_comparable(right, target) by {
        reveal(heap_comparable(HeapTree::Node(node, value, left, right), target));
        if node == target {
            if heap_comparable(left, target) { have heap_comparable(HeapTree::Node(node, value, left, right), target) == heap_comparable(right, target) by { rewrite(heap_comparable(HeapTree::Node(node, value, left, right), target), if node == target { if heap_comparable(left, target) { heap_comparable(right, target) } else { false } } else { if address(node) == address(target) { false } else { if heap_comparable(left, target) { heap_comparable(right, target) } else { false } } }); close(); } close(); } else { have heap_comparable(HeapTree::Node(node, value, left, right), target) == false by { rewrite(heap_comparable(HeapTree::Node(node, value, left, right), target), if node == target { if heap_comparable(left, target) { heap_comparable(right, target) } else { false } } else { if address(node) == address(target) { false } else { if heap_comparable(left, target) { heap_comparable(right, target) } else { false } } }); close(); } close(); }
        } else {
            if address(node) == address(target) { have heap_comparable(HeapTree::Node(node, value, left, right), target) == false by { rewrite(heap_comparable(HeapTree::Node(node, value, left, right), target), if node == target { if heap_comparable(left, target) { heap_comparable(right, target) } else { false } } else { if address(node) == address(target) { false } else { if heap_comparable(left, target) { heap_comparable(right, target) } else { false } } }); close(); } close(); } else {
                if heap_comparable(left, target) { have heap_comparable(HeapTree::Node(node, value, left, right), target) == heap_comparable(right, target) by { rewrite(heap_comparable(HeapTree::Node(node, value, left, right), target), if node == target { if heap_comparable(left, target) { heap_comparable(right, target) } else { false } } else { if address(node) == address(target) { false } else { if heap_comparable(left, target) { heap_comparable(right, target) } else { false } } }); close(); } close(); } else { have heap_comparable(HeapTree::Node(node, value, left, right), target) == false by { rewrite(heap_comparable(HeapTree::Node(node, value, left, right), target), if node == target { if heap_comparable(left, target) { heap_comparable(right, target) } else { false } } else { if address(node) == address(target) { false } else { if heap_comparable(left, target) { heap_comparable(right, target) } else { false } } }); close(); } close(); }
            }
        }
    }
}

int tree_contains(struct tree_node* root, struct tree_node* target) {
    owns t: tree_at(root);
    requires heap_comparable(t.model, target);
    decreases t;
    ensures t.model == old(t.model);
    ensures result == heap_member(old(t.model), target) as int32;
} by {
    match t.model {
        HeapTree::Empty => {
            unfold(t);
            step_until(function.exit);
            let t = fold(tree_at(root), { model: HeapTree::Empty });
            close();
        },
        HeapTree::Node(node, value, left_model, right_model) => {
            have heap_comparable(HeapTree::Node(node, value, left_model, right_model), target) by { rewrite(HeapTree::Node(node, value, left_model, right_model), t.model); close(); }
            apply(heap_comparable_parts(node, value, left_model, right_model, target));
            let { left: l, right: r } = unfold(t);
            have root == target or address(root) != address(target) by { rewrite(root, node); close(); }
            branch { true => { step(); close(); } false => {} }
            branch {
                true => {
                    step();
                    let t = fold(tree_at(root), { model: HeapTree::Node(node, value, left_model, right_model), left: l, right: r });
                    have address(node) == address(target);
                    close();
                }
                false => {}
            }
            have not(address(node) == address(target)) by {
                rewrite(node, root);
                close();
            }
            let { result: found_left } = step(tree_contains, { t: l });
            branch {
                true => {
                    step();
                    have (heap_member(left_model, target) as int32) != 0 by {
                        rewrite(heap_member(left_model, target) as int32, found_left);
                        close();
                    }
                    have heap_member(left_model, target) by {
                        if heap_member(left_model, target) {
                            close();
                        } else {
                            have (heap_member(left_model, target) as int32) == 0 by {
                                rewrite(heap_member(left_model, target), false);
                                close();
                            }
                            close();
                        }
                    }
                    let t = fold(tree_at(root), { model: HeapTree::Node(node, value, left_model, right_model), left: l, right: r });
                    close();
                }
                false => {}
            }
            have (heap_member(left_model, target) as int32) == 0 by {
                rewrite(heap_member(left_model, target) as int32, found_left);
                close();
            }
            have not heap_member(left_model, target) by {
                if heap_member(left_model, target) {
                    have (heap_member(left_model, target) as int32) != 0 by {
                        rewrite(heap_member(left_model, target), true);
                        close();
                    }
                    close();
                } else {
                    close();
                }
            }
            let { result: found_right } = step(tree_contains, { t: r });
            step();
            let t = fold(tree_at(root), { model: HeapTree::Node(node, value, left_model, right_model), left: l, right: r });
            have result == heap_member(old(t.model), target) as int32 by {
                rewrite(old(t.model), HeapTree::Node(node, value, left_model, right_model));
                reveal(heap_member(
                    HeapTree::Node(node, value, left_model, right_model), target));
                rewrite(heap_member(HeapTree::Node(node, value, left_model, right_model), target), (if address(node) == address(target) { true } else { (if heap_member(left_model, target) == true { true } else { heap_member(right_model, target) }) }));
                rewrite(heap_member(left_model, target), false);
                rewrite(result, heap_member(right_model, target) as int32);
                have (if address(node) == address(target) { true } else { (if false == true { true } else { heap_member(right_model, target) }) }) == (if false == true { true } else { heap_member(right_model, target) }) by {
                    close();
                }
                rewrite((if address(node) == address(target) { true } else { (if false == true { true } else { heap_member(right_model, target) }) }), (if false == true { true } else { heap_member(right_model, target) }));
                close();
            }
            close();
        },
    }
}

struct tree_node* tree_leftmost(struct tree_node* root) {
    consumes t: tree_at(root);
    requires t.model != HeapTree::Empty;
    produces ctx: ctx_at(result);
    produces sub: tree_at(result);
    ensures plug(ctx.model, sub.model) == old(t.model);
    ensures heap_left(sub.model) == HeapTree::Empty;
} by {
    step();
    step();
    let ctx = fold(ctx_at(root), { model: Context::Top });
    loop {
        owns ctx: ctx_at(root);
        owns t: tree_at(root);
        decreases t;
        invariant t.model != HeapTree::Empty;
        invariant plug(ctx.model, t.model) == old(t.model);

        initialize by close();
        maintain by {
            match t.model {
                HeapTree::Empty => { close(); },
                HeapTree::Node(identity, value, left_model, right_model) => {
                    have plug(Context::Left(identity, value, right_model, ctx.model), left_model)
                        == old(t.model) by {
                        reveal(plug(Context::Left(identity, value, right_model, ctx.model),
                            left_model));
                        rewrite(plug(Context::Left(identity, value, right_model, ctx.model), left_model), plug(ctx.model, HeapTree::Node(identity, value, left_model, right_model)));
                        rewrite(HeapTree::Node(identity, value, left_model, right_model), t.model);
                        close();
                    }
                    let { left: l, right: rt } = unfold(t);
                    have plug(Context::Left(root, value, right_model, ctx.model), left_model)
                        == old(t.model) by {
                        rewrite(root, identity);
                        close();
                    }
                    let frame = fold(ctx_at(root->left), {
                        model: Context::Left(root, value, right_model, ctx.model),
                        sibling: rt, up: ctx
                    });
                },
            }
        }
    }
    match t.model {
        HeapTree::Empty => { close(); },
        HeapTree::Node(identity, value, left_model, right_model) => {
            have plug(ctx.model, HeapTree::Node(identity, value, left_model, right_model))
                == old(t.model) by {
                rewrite(HeapTree::Node(identity, value, left_model, right_model), t.model);
                close();
            }
            let { left: l, right: rt } = unfold(t);
            have heap_left(HeapTree::Node(identity, value, left_model, right_model))
                == left_model by {
                reveal(heap_left(HeapTree::Node(identity, value, left_model, right_model)));
                close();
            }
            let sub = fold(tree_at(root), {
                model: HeapTree::Node(identity, value, left_model, right_model),
                left: l, right: rt
            });
            step();
            close();
        },
    }
}

struct tree_node* tree_rightmost(struct tree_node* root) {
    consumes t: tree_at(root);
    requires t.model != HeapTree::Empty;
    produces ctx: ctx_at(result);
    produces sub: tree_at(result);
    ensures plug(ctx.model, sub.model) == old(t.model);
    ensures heap_right(sub.model) == HeapTree::Empty;
} by {
    step();
    step();
    let ctx = fold(ctx_at(root), { model: Context::Top });
    loop {
        owns ctx: ctx_at(root);
        owns t: tree_at(root);
        decreases t;
        invariant t.model != HeapTree::Empty;
        invariant plug(ctx.model, t.model) == old(t.model);

        initialize by close();
        maintain by {
            match t.model {
                HeapTree::Empty => { close(); },
                HeapTree::Node(identity, value, left_model, right_model) => {
                    have plug(Context::Right(identity, value, left_model, ctx.model), right_model)
                        == old(t.model) by {
                        reveal(plug(Context::Right(identity, value, left_model, ctx.model),
                            right_model));
                        rewrite(plug(Context::Right(identity, value, left_model, ctx.model), right_model), plug(ctx.model, HeapTree::Node(identity, value, left_model, right_model)));
                        rewrite(HeapTree::Node(identity, value, left_model, right_model), t.model);
                        close();
                    }
                    let { left: l, right: rt } = unfold(t);
                    have plug(Context::Right(root, value, left_model, ctx.model), right_model)
                        == old(t.model) by {
                        rewrite(root, identity);
                        close();
                    }
                    let frame = fold(ctx_at(root->right), {
                        model: Context::Right(root, value, left_model, ctx.model),
                        sibling: l, up: ctx
                    });
                },
            }
        }
    }
    match t.model {
        HeapTree::Empty => { close(); },
        HeapTree::Node(identity, value, left_model, right_model) => {
            have plug(ctx.model, HeapTree::Node(identity, value, left_model, right_model))
                == old(t.model) by {
                rewrite(HeapTree::Node(identity, value, left_model, right_model), t.model);
                close();
            }
            let { left: l, right: rt } = unfold(t);
            have heap_right(HeapTree::Node(identity, value, left_model, right_model))
                == right_model by {
                reveal(heap_right(HeapTree::Node(identity, value, left_model, right_model)));
                close();
            }
            let sub = fold(tree_at(root), {
                model: HeapTree::Node(identity, value, left_model, right_model),
                left: l, right: rt
            });
            step();
            close();
        },
    }
}

spec enum Tree<T> {
    Empty,
    Node(Tree<T>, T, Tree<T>),
}

function tree_size<T>(tree: Tree<T>) -> Nat
    decreases tree
{
    match tree {
        Tree::Empty => Nat::Zero,
        Tree::Node(left, value, right) =>
            Nat::Succ(nat::add(tree_size(left), tree_size(right))),
    }
}

function tree_mirror<T>(tree: Tree<T>) -> Tree<T>
    decreases tree
{
    match tree {
        Tree::Empty => Tree::Empty,
        Tree::Node(left, value, right) =>
            Tree::Node(tree_mirror(right), value, tree_mirror(left)),
    }
}

theorem tree_mirror_twice<T>(tree: Tree<T>) {
    ensures tree_mirror(tree_mirror(tree)) == tree by {
        let ih = induct(tree);
        match tree {
            Tree::Empty => {
                reveal(tree_mirror(Tree<T>::Empty));
                rewrite(tree_mirror(Tree<T>::Empty()), Tree<T>::Empty());
                close();
            }
            Tree::Node(left, value, right) => {
                apply(ih(left));
                apply(ih(right));
                reveal(tree_mirror(Tree::Node(left, value, right)));
                rewrite(tree_mirror(Tree::Node(left, value, right)), Tree::Node(tree_mirror(right), value, tree_mirror(left)));
                reveal(tree_mirror(Tree::Node(tree_mirror(right), value, tree_mirror(left))));
                rewrite(tree_mirror(Tree::Node(tree_mirror(right), value, tree_mirror(left))), Tree::Node(tree_mirror(tree_mirror(left)), value, tree_mirror(tree_mirror(right))));
                rewrite(tree_mirror(tree_mirror(left)), left);
                rewrite(tree_mirror(tree_mirror(right)), right);
                close();
            }
        }
    }
}

theorem tree_mirror_preserves_size<T>(tree: Tree<T>) {
    ensures tree_size(tree_mirror(tree)) == tree_size(tree) by {
        let ih = induct(tree);
        match tree {
            Tree::Empty => {
                reveal(tree_mirror(Tree<T>::Empty));
                rewrite(tree_mirror(Tree<T>::Empty()), Tree<T>::Empty());
                close();
            }
            Tree::Node(left, value, right) => {
                apply(ih(left));
                apply(ih(right));
                reveal(tree_mirror(Tree::Node(left, value, right)));
                rewrite(tree_mirror(Tree::Node(left, value, right)), Tree::Node(tree_mirror(right), value, tree_mirror(left)));
                reveal(tree_size(Tree::Node(tree_mirror(right), value, tree_mirror(left))));
                rewrite(tree_size(Tree::Node(tree_mirror(right), value, tree_mirror(left))), Nat::Succ(nat::add(tree_size(tree_mirror(right)), tree_size(tree_mirror(left)))));
                reveal(tree_size(Tree::Node(left, value, right)));
                rewrite(tree_size(Tree::Node(left, value, right)), Nat::Succ(nat::add(tree_size(left), tree_size(right))));
                rewrite(tree_size(tree_mirror(left)), tree_size(left));
                rewrite(tree_size(tree_mirror(right)), tree_size(right));
                apply(nat::add_commutative(tree_size(right), tree_size(left)));
                rewrite(nat::add(tree_size(right), tree_size(left)), nat::add(tree_size(left), tree_size(right)));
                close();
            }
        }
    }
}
