// Count bounds and intermediate cache validity for arbitrary double-rotation transfers.
verifying "rbtree_size_compute.c";
verifying "rbtree_size_copy.c";
import "rbtree_size_valid_value.click";
import "size_arithmetic.click";

theorem rotation_children_fit(total: int32, left: SizedTree, right: SizedTree, other: SizedTree) {
    requires sized_counts_valid(left) == 1;
    requires sized_counts_valid(right) == 1;
    requires sized_counts_valid(other) == 1;
    requires to_integer(total) == 2 + to_integer(sized_value(left)) + to_integer(sized_value(right)) + to_integer(sized_value(other));
    ensures 0 <= sized_value(left)
        and 0 <= sized_value(right)
        and sized_value(right) <= 2147483646
        and sized_value(left) <= 2147483646 - sized_value(right)
        and defined(1 + sized_value(left))
        and defined(1 + sized_value(left) + sized_value(right))
        and to_integer(1 + sized_value(left) + sized_value(right)) == 1 + to_integer(sized_value(left)) + to_integer(sized_value(right)) by {
        apply(sized_valid_value_nonnegative(left));
        apply(sized_valid_value_nonnegative(right));
        apply(sized_valid_value_nonnegative(other));
        have to_integer(total) <= 2147483647;
        have 1 + to_integer(sized_value(left)) + to_integer(sized_value(right)) <= 2147483647 by {
            deduce(to_integer(total) <= 2147483647,
                to_integer(total) == 2 + to_integer(sized_value(left)) + to_integer(sized_value(right)) + to_integer(sized_value(other)),
                0 <= to_integer(sized_value(other)));
        }
        apply(size_children_fit(sized_value(left), sized_value(right)));
        have sized_value(left) <= 2147483646;
        have defined(1 + sized_value(left));
        apply(size_sum_defined(sized_value(left), sized_value(right)));
        apply(size_sum_as_integer(sized_value(left), sized_value(right)));
        close();
    }
}

// The callback repairs the demoted parent and copies its former count to the pivot.
theorem rotation_counts_left(parent: struct rb_node*, pivot: struct rb_node*, up: struct rb_node*, shade: Color,
    total: int32, repaired: int32, far: SizedTree, middle: SizedTree, other: SizedTree) {
    requires sized_counts_valid(far) == 1;
    requires sized_counts_valid(middle) == 1;
    requires sized_counts_valid(other) == 1;
    requires to_integer(total) == 2 + to_integer(sized_value(far)) + to_integer(sized_value(middle)) + to_integer(sized_value(other));
    requires to_integer(repaired) == 1 + to_integer(sized_value(far)) + to_integer(sized_value(middle));
    ensures sized_counts_valid(SizedTree::Node(parent, pivot, Color::Red, repaired, far, middle)) == 1
        and sized_counts_valid(SizedTree::Node(pivot, up, shade, total,
            SizedTree::Node(parent, pivot, Color::Red, repaired, far, middle), other)) == 1 by {
        apply(sized_valid_node(parent, pivot, Color::Red, repaired, far, middle));
        reveal(sized_value(SizedTree::Node(parent, pivot, Color::Red, repaired, far, middle)));
        have to_integer(total) == 1 + to_integer(sized_value(SizedTree::Node(parent, pivot, Color::Red, repaired, far, middle))) + to_integer(sized_value(other)) by {
            rewrite(sized_value(SizedTree::Node(parent, pivot, Color::Red, repaired, far, middle)), repaired);
            deduce(to_integer(total) == 2 + to_integer(sized_value(far)) + to_integer(sized_value(middle)) + to_integer(sized_value(other)),
                to_integer(repaired) == 1 + to_integer(sized_value(far)) + to_integer(sized_value(middle)));
        }
        apply(sized_valid_node(pivot, up, shade, total, SizedTree::Node(parent, pivot, Color::Red, repaired, far, middle), other));
        close();
    }
}

// The callback repairs the demoted parent and copies its former count to the pivot.
theorem rotation_counts_right(parent: struct rb_node*, pivot: struct rb_node*, up: struct rb_node*, shade: Color,
    total: int32, repaired: int32, far: SizedTree, middle: SizedTree, other: SizedTree) {
    requires sized_counts_valid(far) == 1;
    requires sized_counts_valid(middle) == 1;
    requires sized_counts_valid(other) == 1;
    requires to_integer(total) == 2 + to_integer(sized_value(far)) + to_integer(sized_value(middle)) + to_integer(sized_value(other));
    requires to_integer(repaired) == 1 + to_integer(sized_value(middle)) + to_integer(sized_value(far));
    ensures sized_counts_valid(SizedTree::Node(parent, pivot, Color::Red, repaired, middle, far)) == 1
        and sized_counts_valid(SizedTree::Node(pivot, up, shade, total,
            other, SizedTree::Node(parent, pivot, Color::Red, repaired, middle, far))) == 1 by {
        apply(sized_valid_node(parent, pivot, Color::Red, repaired, middle, far));
        reveal(sized_value(SizedTree::Node(parent, pivot, Color::Red, repaired, middle, far)));
        have to_integer(total) == 1 + to_integer(sized_value(other)) + to_integer(sized_value(SizedTree::Node(parent, pivot, Color::Red, repaired, middle, far))) by {
            rewrite(sized_value(SizedTree::Node(parent, pivot, Color::Red, repaired, middle, far)), repaired);
            deduce(to_integer(total) == 2 + to_integer(sized_value(far)) + to_integer(sized_value(middle)) + to_integer(sized_value(other)),
                to_integer(repaired) == 1 + to_integer(sized_value(middle)) + to_integer(sized_value(far)));
        }
        apply(sized_valid_node(pivot, up, shade, total, other, SizedTree::Node(parent, pivot, Color::Red, repaired, middle, far)));
        close();
    }
}

// The first callback returns the old parent count at the pivot. Its two
// children are the repaired parent and the next transfer. The second call
// moves that transfer under the grandparent alongside the uncle.
theorem second_rotation_total(grand: int32, pivot: int32,
    repaired: SizedTree, transfer: SizedTree, uncle: SizedTree) {
    requires to_integer(grand) == 1 + to_integer(pivot) + to_integer(sized_value(uncle));
    requires to_integer(pivot) == 1 + to_integer(sized_value(repaired)) + to_integer(sized_value(transfer));
    ensures to_integer(grand) == 2 + to_integer(sized_value(transfer))
        + to_integer(sized_value(uncle)) + to_integer(sized_value(repaired)) by {
        deduce(to_integer(grand) == 1 + to_integer(pivot) + to_integer(sized_value(uncle)),
            to_integer(pivot) == 1 + to_integer(sized_value(repaired)) + to_integer(sized_value(transfer)));
    }
}
