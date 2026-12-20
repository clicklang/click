verifying "rbtree_size_compute.c";
verifying "rbtree_size_copy.c";
import "rbtree_size_copy.click";
import "size_arithmetic.click";

resource optional_size(node: struct rb_node*) {
    field value: int32;
    if node != 0 {
        owns (node as (uint8 *) as (struct sized_node *))->size;
        fact (node as (uint8 *) as (struct sized_node *))->size == value;
    }
}

int32 compute_size(struct sized_node* node, int32 exit) {
    requires node != 0;
    requires defined(&node->size);
    views node->rb.rb_left;
    views node->rb.rb_right;
    owns parent: size_metadata(node as (uint8 *) as (struct rb_node *));
    owns left: optional_size(node->rb.rb_left);
    owns right: optional_size(node->rb.rb_right);
    requires node->rb.rb_left != 0 or left.value == 0;
    requires node->rb.rb_right != 0 or right.value == 0;
    requires node->rb.rb_left != node as (uint8 *) as (struct rb_node *);
    requires node->rb.rb_right != node as (uint8 *) as (struct rb_node *);
    requires 0 <= left.value;
    requires 0 <= right.value;
    requires right.value <= 2147483646;
    requires left.value <= 2147483646 - right.value;
    ensures parent.value == 1 + old(left.value) + old(right.value);
    ensures left.value == old(left.value);
    ensures right.value == old(right.value);
    ensures result == 0 or result == 1;
    ensures result == 0 or old(parent.value) == 1 + old(left.value) + old(right.value);
} by {
    if node->rb.rb_left != 0 {
        if node->rb.rb_right != 0 {
            unfold(left);
            unfold(right);
            unfold(parent);
            apply(size_sum_defined(old(left.value), old(right.value)));
            if exit == 0 {
                step_until(function.exit);
                have separate(memory((&node->size)[0..1]), memory((node->rb.rb_left as (uint8 *) as (struct sized_node *))->size));
                have separate(statement(4).footprint, memory((node->rb.rb_left as (uint8 *) as (struct sized_node *))->size));
                have at(statement(4).exit, (node->rb.rb_left as (uint8 *) as (struct sized_node *))->size) == at(statement(4).entry, (node->rb.rb_left as (uint8 *) as (struct sized_node *))->size) by {
                    preserve(memory((node->rb.rb_left as (uint8 *) as (struct sized_node *))->size), statement(4));
                }
                have separate(memory((&node->size)[0..1]), memory((node->rb.rb_right as (uint8 *) as (struct sized_node *))->size));
                have separate(statement(4).footprint, memory((node->rb.rb_right as (uint8 *) as (struct sized_node *))->size));
                have at(statement(4).exit, (node->rb.rb_right as (uint8 *) as (struct sized_node *))->size) == at(statement(4).entry, (node->rb.rb_right as (uint8 *) as (struct sized_node *))->size) by {
                    preserve(memory((node->rb.rb_right as (uint8 *) as (struct sized_node *))->size), statement(4));
                }
                fold(left);
                fold(right);
                let parent = fold(size_metadata(node as (uint8 *) as (struct rb_node *)), {
                    value: 1 + old(left.value) + old(right.value)
                });
                close();
            } else {
                step_until(statement(3).entry);
                if node->size == size {
                    step_until(function.exit);
                    fold(left);
                    fold(right);
                    let parent = fold(size_metadata(node as (uint8 *) as (struct rb_node *)), {
                        value: 1 + old(left.value) + old(right.value)
                    });
                    close();
                } else {
                    step_until(function.exit);
                    have separate(memory((&node->size)[0..1]), memory((node->rb.rb_left as (uint8 *) as (struct sized_node *))->size));
                    have separate(statement(4).footprint, memory((node->rb.rb_left as (uint8 *) as (struct sized_node *))->size));
                    have at(statement(4).exit, (node->rb.rb_left as (uint8 *) as (struct sized_node *))->size) == at(statement(4).entry, (node->rb.rb_left as (uint8 *) as (struct sized_node *))->size) by {
                        preserve(memory((node->rb.rb_left as (uint8 *) as (struct sized_node *))->size), statement(4));
                    }
                    have separate(memory((&node->size)[0..1]), memory((node->rb.rb_right as (uint8 *) as (struct sized_node *))->size));
                    have separate(statement(4).footprint, memory((node->rb.rb_right as (uint8 *) as (struct sized_node *))->size));
                    have at(statement(4).exit, (node->rb.rb_right as (uint8 *) as (struct sized_node *))->size) == at(statement(4).entry, (node->rb.rb_right as (uint8 *) as (struct sized_node *))->size) by {
                        preserve(memory((node->rb.rb_right as (uint8 *) as (struct sized_node *))->size), statement(4));
                    }
                    fold(left);
                    fold(right);
                    let parent = fold(size_metadata(node as (uint8 *) as (struct rb_node *)), {
                        value: 1 + old(left.value) + old(right.value)
                    });
                    close();
                }
            }
        } else {
            have old(right.value) == 0 by {
 cases {
 node->rb.rb_right != 0 => { close(); }
 right.value == 0 => { close(); }
 }
 }
            unfold(left);
            unfold(right);
            unfold(parent);
            apply(size_sum_defined(old(left.value), old(right.value)));
            if exit == 0 {
                step_until(function.exit);
                have separate(memory((&node->size)[0..1]), memory((node->rb.rb_left as (uint8 *) as (struct sized_node *))->size));
                have separate(statement(4).footprint, memory((node->rb.rb_left as (uint8 *) as (struct sized_node *))->size));
                have at(statement(4).exit, (node->rb.rb_left as (uint8 *) as (struct sized_node *))->size) == at(statement(4).entry, (node->rb.rb_left as (uint8 *) as (struct sized_node *))->size) by {
                    preserve(memory((node->rb.rb_left as (uint8 *) as (struct sized_node *))->size), statement(4));
                }
                fold(left);
                fold(right);
                let parent = fold(size_metadata(node as (uint8 *) as (struct rb_node *)), {
                    value: 1 + old(left.value) + old(right.value)
                });
                close();
            } else {
                step_until(statement(3).entry);
                if node->size == size {
                    step_until(function.exit);
                    fold(left);
                    fold(right);
                    let parent = fold(size_metadata(node as (uint8 *) as (struct rb_node *)), {
                        value: 1 + old(left.value) + old(right.value)
                    });
                    close();
                } else {
                    step_until(function.exit);
                    have separate(memory((&node->size)[0..1]), memory((node->rb.rb_left as (uint8 *) as (struct sized_node *))->size));
                    have separate(statement(4).footprint, memory((node->rb.rb_left as (uint8 *) as (struct sized_node *))->size));
                    have at(statement(4).exit, (node->rb.rb_left as (uint8 *) as (struct sized_node *))->size) == at(statement(4).entry, (node->rb.rb_left as (uint8 *) as (struct sized_node *))->size) by {
                        preserve(memory((node->rb.rb_left as (uint8 *) as (struct sized_node *))->size), statement(4));
                    }
                    fold(left);
                    fold(right);
                    let parent = fold(size_metadata(node as (uint8 *) as (struct rb_node *)), {
                        value: 1 + old(left.value) + old(right.value)
                    });
                    close();
                }
            }
        }
    } else {
        have old(left.value) == 0 by {
 cases {
 node->rb.rb_left != 0 => { close(); }
 left.value == 0 => { close(); }
 }
 }
        if node->rb.rb_right != 0 {
            unfold(left);
            unfold(right);
            unfold(parent);
            apply(size_sum_defined(old(left.value), old(right.value)));
            if exit == 0 {
                step_until(function.exit);
                have separate(memory((&node->size)[0..1]), memory((node->rb.rb_right as (uint8 *) as (struct sized_node *))->size));
                have separate(statement(4).footprint, memory((node->rb.rb_right as (uint8 *) as (struct sized_node *))->size));
                have at(statement(4).exit, (node->rb.rb_right as (uint8 *) as (struct sized_node *))->size) == at(statement(4).entry, (node->rb.rb_right as (uint8 *) as (struct sized_node *))->size) by {
                    preserve(memory((node->rb.rb_right as (uint8 *) as (struct sized_node *))->size), statement(4));
                }
                fold(left);
                fold(right);
                let parent = fold(size_metadata(node as (uint8 *) as (struct rb_node *)), {
                    value: 1 + old(left.value) + old(right.value)
                });
                close();
            } else {
                step_until(statement(3).entry);
                if node->size == size {
                    step_until(function.exit);
                    fold(left);
                    fold(right);
                    let parent = fold(size_metadata(node as (uint8 *) as (struct rb_node *)), {
                        value: 1 + old(left.value) + old(right.value)
                    });
                    close();
                } else {
                    step_until(function.exit);
                    have separate(memory((&node->size)[0..1]), memory((node->rb.rb_right as (uint8 *) as (struct sized_node *))->size));
                    have separate(statement(4).footprint, memory((node->rb.rb_right as (uint8 *) as (struct sized_node *))->size));
                    have at(statement(4).exit, (node->rb.rb_right as (uint8 *) as (struct sized_node *))->size) == at(statement(4).entry, (node->rb.rb_right as (uint8 *) as (struct sized_node *))->size) by {
                        preserve(memory((node->rb.rb_right as (uint8 *) as (struct sized_node *))->size), statement(4));
                    }
                    fold(left);
                    fold(right);
                    let parent = fold(size_metadata(node as (uint8 *) as (struct rb_node *)), {
                        value: 1 + old(left.value) + old(right.value)
                    });
                    close();
                }
            }
        } else {
            have old(right.value) == 0 by {
 cases {
 node->rb.rb_right != 0 => { close(); }
 right.value == 0 => { close(); }
 }
 }
            unfold(left);
            unfold(right);
            unfold(parent);
            apply(size_sum_defined(old(left.value), old(right.value)));
            if exit == 0 {
                step_until(function.exit);
                fold(left);
                fold(right);
                let parent = fold(size_metadata(node as (uint8 *) as (struct rb_node *)), {
                    value: 1 + old(left.value) + old(right.value)
                });
                close();
            } else {
                step_until(statement(3).entry);
                if node->size == size {
                    step_until(function.exit);
                    fold(left);
                    fold(right);
                    let parent = fold(size_metadata(node as (uint8 *) as (struct rb_node *)), {
                        value: 1 + old(left.value) + old(right.value)
                    });
                    close();
                } else {
                    step_until(function.exit);
                    fold(left);
                    fold(right);
                    let parent = fold(size_metadata(node as (uint8 *) as (struct rb_node *)), {
                        value: 1 + old(left.value) + old(right.value)
                    });
                    close();
                }
            }
        }
    }
}

contract int32 ComputeSize(struct sized_node* node, int32 exit) {
    requires node != 0;
    requires defined(&node->size);
    views node->rb.rb_left;
    views node->rb.rb_right;
    owns parent: size_metadata(node as (uint8 *) as (struct rb_node *));
    owns left: optional_size(node->rb.rb_left);
    owns right: optional_size(node->rb.rb_right);
    requires node->rb.rb_left != 0 or left.value == 0;
    requires node->rb.rb_right != 0 or right.value == 0;
    requires node->rb.rb_left != node as (uint8 *) as (struct rb_node *);
    requires node->rb.rb_right != node as (uint8 *) as (struct rb_node *);
    requires node->rb.rb_left == 0 or separate(memory(node->rb.rb_left), memory((node->rb.rb_left as (uint8 *) as (struct sized_node *))->size));
    requires node->rb.rb_left == 0 or separate(memory(node->rb.rb_right), memory((node->rb.rb_left as (uint8 *) as (struct sized_node *))->size));
    requires node->rb.rb_right == 0 or separate(memory(node->rb.rb_left), memory((node->rb.rb_right as (uint8 *) as (struct sized_node *))->size));
    requires node->rb.rb_right == 0 or separate(memory(node->rb.rb_right), memory((node->rb.rb_right as (uint8 *) as (struct sized_node *))->size));
    requires 0 <= left.value;
    requires 0 <= right.value;
    requires right.value <= 2147483646;
    requires left.value <= 2147483646 - right.value;
    ensures parent.value == 1 + old(left.value) + old(right.value);
    ensures left.value == old(left.value);
    ensures right.value == old(right.value);
    ensures result == 0 or result == 1;
    ensures result == 0 or old(parent.value) == 1 + old(left.value) + old(right.value);
}

// Call effects check the joined view of the two adjacent child links.
theorem separate_size_write_from_child_links<T>(links: T*, cache: Resource) {
    requires separate(memory(links[0..1]), cache);
    requires separate(memory(links[1..2]), cache);
    ensures separate(cache, memory(links[0..2])) by {
        apply(click::separation::separate_star(memory(links[0..1]), memory(links[1..2]), cache));
        apply(click::separation::contains_joined_ranges(links, 0, 1, 2));
        apply(click::separation::contains_refl(cache));
        apply(click::separation::separate_restrict(
            memory(links[0..1]) * memory(links[1..2]), cache, memory(links[0..2]), cache));
        apply(click::separation::separate_symm(memory(links[0..2]), cache));
    }
}

theorem compute_size_has_size_contract()
    executes compute_size(struct sized_node* node, int32 exit) {
    ensures ComputeSize(&compute_size) as { parent: p, left: l, right: r } by {
        apply(size_sum_defined(l.value, r.value));
        // The cache slot begins after the two child links.
        have separate(memory({node->rb.rb_right, node->rb.rb_left}), memory(node->size)) by close();
        apply(click::separation::separate_symm(
            memory({node->rb.rb_right, node->rb.rb_left}), memory(node->size)));
        if node->rb.rb_left != 0 {
            if node->rb.rb_right != 0 {
                have separate(memory(node->rb.rb_left), memory((node->rb.rb_left as (uint8 *) as (struct sized_node *))->size)) by {
                    cases {
                        node->rb.rb_left == 0 => { close(); }
                        separate(memory(node->rb.rb_left), memory((node->rb.rb_left as (uint8 *) as (struct sized_node *))->size)) => { close(); }
                    }
                }
                have separate(memory(node->rb.rb_right), memory((node->rb.rb_left as (uint8 *) as (struct sized_node *))->size)) by {
                    cases {
                        node->rb.rb_left == 0 => { close(); }
                        separate(memory(node->rb.rb_right), memory((node->rb.rb_left as (uint8 *) as (struct sized_node *))->size)) => { close(); }
                    }
                }
                have separate(memory(node->rb.rb_left), memory((node->rb.rb_right as (uint8 *) as (struct sized_node *))->size)) by {
                    cases {
                        node->rb.rb_right == 0 => { close(); }
                        separate(memory(node->rb.rb_left), memory((node->rb.rb_right as (uint8 *) as (struct sized_node *))->size)) => { close(); }
                    }
                }
                have separate(memory(node->rb.rb_right), memory((node->rb.rb_right as (uint8 *) as (struct sized_node *))->size)) by {
                    cases {
                        node->rb.rb_right == 0 => { close(); }
                        separate(memory(node->rb.rb_right), memory((node->rb.rb_right as (uint8 *) as (struct sized_node *))->size)) => { close(); }
                    }
                }
                apply(separate_size_write_from_child_links(&node->rb.rb_right,
                    memory((node->rb.rb_left as (uint8 *) as (struct sized_node *))->size)));
                apply(separate_size_write_from_child_links(&node->rb.rb_right,
                    memory((node->rb.rb_right as (uint8 *) as (struct sized_node *))->size)));
                step(compute_size, { parent: p, left: l, right: r });
                close();
            } else {
                have separate(memory(node->rb.rb_left), memory((node->rb.rb_left as (uint8 *) as (struct sized_node *))->size)) by {
                    cases {
                        node->rb.rb_left == 0 => { close(); }
                        separate(memory(node->rb.rb_left), memory((node->rb.rb_left as (uint8 *) as (struct sized_node *))->size)) => { close(); }
                    }
                }
                have separate(memory(node->rb.rb_right), memory((node->rb.rb_left as (uint8 *) as (struct sized_node *))->size)) by {
                    cases {
                        node->rb.rb_left == 0 => { close(); }
                        separate(memory(node->rb.rb_right), memory((node->rb.rb_left as (uint8 *) as (struct sized_node *))->size)) => { close(); }
                    }
                }
                apply(separate_size_write_from_child_links(&node->rb.rb_right,
                    memory((node->rb.rb_left as (uint8 *) as (struct sized_node *))->size)));
                step(compute_size, { parent: p, left: l, right: r });
                close();
            }
        } else {
            if node->rb.rb_right != 0 {
                have separate(memory(node->rb.rb_left), memory((node->rb.rb_right as (uint8 *) as (struct sized_node *))->size)) by {
                    cases {
                        node->rb.rb_right == 0 => { close(); }
                        separate(memory(node->rb.rb_left), memory((node->rb.rb_right as (uint8 *) as (struct sized_node *))->size)) => { close(); }
                    }
                }
                have separate(memory(node->rb.rb_right), memory((node->rb.rb_right as (uint8 *) as (struct sized_node *))->size)) by {
                    cases {
                        node->rb.rb_right == 0 => { close(); }
                        separate(memory(node->rb.rb_right), memory((node->rb.rb_right as (uint8 *) as (struct sized_node *))->size)) => { close(); }
                    }
                }
                apply(separate_size_write_from_child_links(&node->rb.rb_right,
                    memory((node->rb.rb_right as (uint8 *) as (struct sized_node *))->size)));
                step(compute_size, { parent: p, left: l, right: r });
                close();
            } else {
                step(compute_size, { parent: p, left: l, right: r });
                close();
            }
        }
    }
}


tactic child_size_separation(node: struct sized_node*, child: struct rb_node*) {
    owns node->rb;
    owns metadata: optional_size(child);
    requires child != 0;
    ensures metadata.value == old(metadata.value);
    ensures separate(memory(node->rb.rb_left), memory((child as (uint8 *) as (struct sized_node *))->size));
    ensures separate(memory(node->rb.rb_right), memory((child as (uint8 *) as (struct sized_node *))->size));
} by {
    unfold(metadata);
    have separate(memory(node->rb.rb_left), memory((child as (uint8 *) as (struct sized_node *))->size)) by close();
    have separate(memory(node->rb.rb_right), memory((child as (uint8 *) as (struct sized_node *))->size)) by close();
    fold(metadata);
}
