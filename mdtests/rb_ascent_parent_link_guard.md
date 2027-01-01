# an rbtree ascent whose guard reads the parent's link through the frame

This is an ascent on the parameter-keyed rbtree shapes `rb_at(p, parent)` and
`ctx_at(child, parent, root)` under a short-circuit guard whose second
conjunct is the one `rb_next` actually writes: `node == parent->rb_right`. Every
iteration consumes one frame — unfold the frame, take the C step that moves the
cursor up, fold the node the frame owned into a larger subtree — and the measure
is the context, `decreases c;`.

The packed-word facts also state the full masked pointer cast, not only its
numeric address. After `parent = rb_parent(node)`, that relationship identifies
the held outer frame at the new parent with its provenance and bounds intact.

What is new is where the guard reads. `parent->rb_right` is not the focused
node's own cell; it belongs to the folded frame `c`, and at a loop head no arm
of the three-constructor `Context` is selected, so the whole guard used to be
refused as undecided: "the loop condition could not be evaluated on this path".
The guard decides itself. A short-circuit conjunct is read under the truth of
the conjuncts before it, `parent != 0` contradicts the `Top` arm's own
`fact parent == 0`, and the two arms that remain both own `parent->rb_right`.
So the cell is readable whichever way the model turns out, and the loop head
publishes it as a view — read authority only, with the frame still folded and
still owned exactly where it was. A cell only one of the possible arms owned
would not be published, and the guard would still be refused.

The C is a minimal translation of the Linux guard. `rb_next` writes
`while ((parent = rb_parent(node)) && node == parent->rb_right) node = parent;`,
whose simple variable assignment expression is now supported. This older
translation keeps the assignment in the body because it isolates folded-frame
guard reads independently of expression lowering.

The contract consumes the walk's instances and produces none. The ascent stops
either at the root or at the first node that is not its parent's right child,
and no contract can name the second position: `ctx_at(child, parent, root)` and
`rb_at(p, parent)` take the focused node's parent, and a produced instance's
arguments are the entry-time ones. That is gap 35, which package C1b re-keys the
model to fix. What this fixture states at the exit is what the loop proved on
the way: `plug(c.model, t.model)` is unchanged from the entry model at every
iteration, and the focused node is not null.

The comparison owes that `node` and `parent->rb_right` can be compared, but only where
`parent != 0`. The contract and an invariant say so, and each pass shows it for the next
frame: the right child is null, or is the sibling beside `node`, or is `node`.

```c filename=rbtree.h
#ifndef RBTREE_H
#define RBTREE_H
#define NULL 0
#define RB_RED 0
#define RB_BLACK 1

struct rb_node {
    unsigned long __rb_parent_color;
    struct rb_node *rb_right;
    struct rb_node *rb_left;
} __attribute__((aligned(sizeof(long))));

struct rb_root {
    struct rb_node *rb_node;
};

static inline struct rb_node *rb_parent(struct rb_node *r) {
    return (struct rb_node *)(r->__rb_parent_color & ~3);
}
#endif
```

```c filename=rb_ascent_parent_link_guard.c
#include "rbtree.h"

struct rb_node *rb_up_while_right_child(struct rb_node *node,
                                        struct rb_node *parent,
                                        struct rb_root *root) {
    while (parent != 0 && node == parent->rb_right) {
        node = parent;
        parent = rb_parent(node);
    }

    return node;
}
```

```click
verifying "rb_ascent_parent_link_guard.c";

spec enum Color { Red, Black }

spec enum RbTree {
    Empty,
    Node(struct rb_node*, Color, RbTree, RbTree),
}

spec enum Context {
    Top,
    Left(struct rb_node*, struct rb_node*, Color, RbTree, Context),
    Right(struct rb_node*, struct rb_node*, Color, RbTree, Context),
}

function color_bit(color: Color) -> int {
    match color {
        Color::Red => 0,
        Color::Black => 1,
    }
}

resource rb_at(p: struct rb_node*, parent: struct rb_node*) {
    field model: RbTree;
    match model {
        RbTree::Empty => { fact p == 0; },
        RbTree::Node(identity, color, left_model, right_model) => {
            owns p->__rb_parent_color;
            owns p->rb_left;
            owns p->rb_right;
            owns left: rb_at(p->rb_left, p);
            owns right: rb_at(p->rb_right, p);
            fact p != 0;
            fact p == identity;
            fact aligned(p, 8);
            fact aligned(parent, 8);
            fact p->__rb_parent_color == address(parent) + (p->__rb_parent_color & 1);
            fact ((p->__rb_parent_color & ~3) as (struct rb_node *)) == parent;
            fact (p->__rb_parent_color & 1) == color_bit(color);
            fact left.model == left_model;
            fact right.model == right_model;
        },
    }
}

resource ctx_at(child: struct rb_node*, parent: struct rb_node*,
                root: struct rb_root*) {
    field model: Context;
    match model {
        Context::Top => {
            owns root->rb_node;
            fact root != 0;
            fact parent == 0;
            fact root->rb_node == child;
        },
        Context::Left(identity, grandparent, color, sibling_model, up_model) => {
            owns parent->__rb_parent_color;
            owns parent->rb_left;
            owns parent->rb_right;
            owns sibling: rb_at(parent->rb_right, parent);
            owns up: ctx_at(parent, grandparent, root);
            fact parent != 0;
            fact parent == identity;
            fact aligned(parent, 8);
            fact aligned(grandparent, 8);
            fact parent->rb_left == child;
            fact parent->__rb_parent_color
                == address(grandparent) + (parent->__rb_parent_color & 1);
            fact ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == grandparent;
            fact (parent->__rb_parent_color & 1) == color_bit(color);
            fact sibling.model == sibling_model;
            fact up.model == up_model;
        },
        Context::Right(identity, grandparent, color, sibling_model, up_model) => {
            owns parent->__rb_parent_color;
            owns parent->rb_left;
            owns parent->rb_right;
            owns sibling: rb_at(parent->rb_left, parent);
            owns up: ctx_at(parent, grandparent, root);
            fact parent != 0;
            fact parent == identity;
            fact aligned(parent, 8);
            fact aligned(grandparent, 8);
            fact parent->rb_right == child;
            fact parent->__rb_parent_color
                == address(grandparent) + (parent->__rb_parent_color & 1);
            fact ((parent->__rb_parent_color & ~3) as (struct rb_node *)) == grandparent;
            fact (parent->__rb_parent_color & 1) == color_bit(color);
            fact sibling.model == sibling_model;
            fact up.model == up_model;
        },
    }
}

function plug(ctx: Context, sub: RbTree) -> RbTree
    decreases ctx
{
    match ctx {
        Context::Top => sub,
        Context::Left(identity, grandparent, color, sibling_model, up_model) =>
            plug(up_model, RbTree::Node(identity, color, sub, sibling_model)),
        Context::Right(identity, grandparent, color, sibling_model, up_model) =>
            plug(up_model, RbTree::Node(identity, color, sibling_model, sub)),
    }
}

struct rb_node* rb_up_while_right_child(struct rb_node* node, struct rb_node* parent,
                                        struct rb_root* root) {
    consumes c: ctx_at(node, parent, root);
    consumes t: rb_at(node, parent);
    requires t.model != RbTree::Empty;
    requires parent != 0 implies (node == parent->rb_right
        or address(node) != address(parent->rb_right));
    ensures result != 0;
} by {
    loop {
        decreases c;
        owns c: ctx_at(node, parent, root);
        owns t: rb_at(node, parent);
        invariant t.model != RbTree::Empty;
        invariant plug(c.model, t.model) == plug(old(c.model), old(t.model));
        invariant parent != 0 implies (node == parent->rb_right
            or address(node) != address(parent->rb_right));

        initialize by close();
        maintain by {
            match c.model {
                Context::Top => { close(); },
                Context::Left(identity, grandparent, color, sibling_model, up_model) => {
                    match up_model {
                        Context::Top => {
                            finish();
                            have plug(up_model,
                                      RbTree::Node(identity, color, t.model, sibling_model))
                                == plug(old(c.model), old(t.model)) by {
                                reveal(plug(Context::Left(identity, grandparent, color,
                                                          sibling_model, up_model), t.model));
                                rewrite(plug(up_model,
                                             RbTree::Node(identity, color, t.model, sibling_model)), plug(Context::Left(identity, grandparent, color,
                                                          sibling_model, up_model), t.model));
                                rewrite(Context::Left(identity, grandparent, color,
                                                      sibling_model, up_model), c.model);
                                close();
                            }
                            let { sibling: s, up: u } = unfold(c);
                            step_until(loop(0).back_edge);
                            unfold(u);
                            have parent != 0 implies (node == parent->rb_right
                                    or address(node) != address(parent->rb_right)) by { close(); }
                            let next = fold(ctx_at(node, parent, root), { model: Context::Top });
                            let lifted = fold(rb_at(node, parent), {
                                model: RbTree::Node(identity, color, t.model, sibling_model),
                                left: t, right: s
                            });
                        },
                        Context::Left(up_identity, up_grandparent, up_color, up_sibling, up_up) => {
                            match up_sibling {
                                RbTree::Empty => {
                                    finish();
                                    have plug(up_model,
                                              RbTree::Node(identity, color, t.model, sibling_model))
                                        == plug(old(c.model), old(t.model)) by {
                                        reveal(plug(Context::Left(identity, grandparent, color,
                                                                  sibling_model, up_model), t.model));
                                        rewrite(plug(up_model,
                                                     RbTree::Node(identity, color, t.model, sibling_model)), plug(Context::Left(identity, grandparent, color,
                                                                  sibling_model, up_model), t.model));
                                        rewrite(Context::Left(identity, grandparent, color,
                                                              sibling_model, up_model), c.model);
                                        close();
                                    }
                                    let { sibling: s, up: u } = unfold(c);
                                    step_until(loop(0).back_edge);
                                    let { sibling: beside, up: above } = unfold(u);
                                    unfold(beside);
                                    have parent != 0 implies (node == parent->rb_right
                                            or address(node) != address(parent->rb_right)) by { close(); }
                                    let other = fold(rb_at(parent->rb_right, parent), { model: RbTree::Empty });
                                    let next = fold(ctx_at(node, parent, root), {
                                        model: Context::Left(up_identity, up_grandparent, up_color,
                                                       up_sibling, up_up),
                                        sibling: other, up: above
                                    });
                                    let lifted = fold(rb_at(node, parent), {
                                        model: RbTree::Node(identity, color, t.model, sibling_model),
                                        left: t, right: s
                                    });
                                },
                                RbTree::Node(s_identity, s_color, s_left, s_right) => {
                                    finish();
                                    have plug(up_model,
                                              RbTree::Node(identity, color, t.model, sibling_model))
                                        == plug(old(c.model), old(t.model)) by {
                                        reveal(plug(Context::Left(identity, grandparent, color,
                                                                  sibling_model, up_model), t.model));
                                        rewrite(plug(up_model,
                                                     RbTree::Node(identity, color, t.model, sibling_model)), plug(Context::Left(identity, grandparent, color,
                                                                  sibling_model, up_model), t.model));
                                        rewrite(Context::Left(identity, grandparent, color,
                                                              sibling_model, up_model), c.model);
                                        close();
                                    }
                                    let { sibling: s, up: u } = unfold(c);
                                    step_until(loop(0).back_edge);
                                    let { sibling: beside, up: above } = unfold(u);
                                    let { left: beside_left, right: beside_right } = unfold(beside);
                                    have separate(memory(node->__rb_parent_color),
                                                 memory(parent->rb_right->__rb_parent_color)) by { close(); }
                                    have address(node) != address(parent->rb_right) by deduce(
                                        separate(memory(node->__rb_parent_color),
                                                     memory(parent->rb_right->__rb_parent_color))
                                    );
                                    have parent != 0 implies (node == parent->rb_right
                                            or address(node) != address(parent->rb_right)) by { close(); }
                                    let other = fold(rb_at(parent->rb_right, parent), {
                                        model: RbTree::Node(s_identity, s_color, s_left, s_right),
                                        left: beside_left, right: beside_right
                                    });
                                    let next = fold(ctx_at(node, parent, root), {
                                        model: Context::Left(up_identity, up_grandparent, up_color,
                                                       up_sibling, up_up),
                                        sibling: other, up: above
                                    });
                                    let lifted = fold(rb_at(node, parent), {
                                        model: RbTree::Node(identity, color, t.model, sibling_model),
                                        left: t, right: s
                                    });
                                },
                            }
                        },
                        Context::Right(up_identity, up_grandparent, up_color, up_sibling, up_up) => {
                            finish();
                            have plug(up_model,
                                      RbTree::Node(identity, color, t.model, sibling_model))
                                == plug(old(c.model), old(t.model)) by {
                                reveal(plug(Context::Left(identity, grandparent, color,
                                                          sibling_model, up_model), t.model));
                                rewrite(plug(up_model,
                                             RbTree::Node(identity, color, t.model, sibling_model)), plug(Context::Left(identity, grandparent, color,
                                                          sibling_model, up_model), t.model));
                                rewrite(Context::Left(identity, grandparent, color,
                                                      sibling_model, up_model), c.model);
                                close();
                            }
                            let { sibling: s, up: u } = unfold(c);
                            step_until(loop(0).back_edge);
                            let { sibling: beside, up: above } = unfold(u);
                            have parent != 0 implies (node == parent->rb_right
                                    or address(node) != address(parent->rb_right)) by { close(); }
                            let next = fold(ctx_at(node, parent, root), {
                                model: Context::Right(up_identity, up_grandparent, up_color,
                                               up_sibling, up_up),
                                sibling: beside, up: above
                            });
                            let lifted = fold(rb_at(node, parent), {
                                model: RbTree::Node(identity, color, t.model, sibling_model),
                                left: t, right: s
                            });
                        },
                    }
                },
                Context::Right(identity, grandparent, color, sibling_model, up_model) => {
                    match up_model {
                        Context::Top => {
                            finish();
                            have plug(up_model,
                                      RbTree::Node(identity, color, sibling_model, t.model))
                                == plug(old(c.model), old(t.model)) by {
                                reveal(plug(Context::Right(identity, grandparent, color,
                                                           sibling_model, up_model), t.model));
                                rewrite(plug(up_model,
                                             RbTree::Node(identity, color, sibling_model, t.model)), plug(Context::Right(identity, grandparent, color,
                                                           sibling_model, up_model), t.model));
                                rewrite(Context::Right(identity, grandparent, color,
                                                       sibling_model, up_model), c.model);
                                close();
                            }
                            let { sibling: s, up: u } = unfold(c);
                            step_until(loop(0).back_edge);
                            unfold(u);
                            have parent != 0 implies (node == parent->rb_right
                                    or address(node) != address(parent->rb_right)) by { close(); }
                            let next = fold(ctx_at(node, parent, root), { model: Context::Top });
                            let lifted = fold(rb_at(node, parent), {
                                model: RbTree::Node(identity, color, sibling_model, t.model),
                                left: s, right: t
                            });
                        },
                        Context::Left(up_identity, up_grandparent, up_color, up_sibling, up_up) => {
                            match up_sibling {
                                RbTree::Empty => {
                                    finish();
                                    have plug(up_model,
                                              RbTree::Node(identity, color, sibling_model, t.model))
                                        == plug(old(c.model), old(t.model)) by {
                                        reveal(plug(Context::Right(identity, grandparent, color,
                                                                   sibling_model, up_model), t.model));
                                        rewrite(plug(up_model,
                                                     RbTree::Node(identity, color, sibling_model, t.model)), plug(Context::Right(identity, grandparent, color,
                                                                   sibling_model, up_model), t.model));
                                        rewrite(Context::Right(identity, grandparent, color,
                                                               sibling_model, up_model), c.model);
                                        close();
                                    }
                                    let { sibling: s, up: u } = unfold(c);
                                    step_until(loop(0).back_edge);
                                    let { sibling: beside, up: above } = unfold(u);
                                    unfold(beside);
                                    have parent != 0 implies (node == parent->rb_right
                                            or address(node) != address(parent->rb_right)) by { close(); }
                                    let other = fold(rb_at(parent->rb_right, parent), { model: RbTree::Empty });
                                    let next = fold(ctx_at(node, parent, root), {
                                        model: Context::Left(up_identity, up_grandparent, up_color,
                                                       up_sibling, up_up),
                                        sibling: other, up: above
                                    });
                                    let lifted = fold(rb_at(node, parent), {
                                        model: RbTree::Node(identity, color, sibling_model, t.model),
                                        left: s, right: t
                                    });
                                },
                                RbTree::Node(s_identity, s_color, s_left, s_right) => {
                                    finish();
                                    have plug(up_model,
                                              RbTree::Node(identity, color, sibling_model, t.model))
                                        == plug(old(c.model), old(t.model)) by {
                                        reveal(plug(Context::Right(identity, grandparent, color,
                                                                   sibling_model, up_model), t.model));
                                        rewrite(plug(up_model,
                                                     RbTree::Node(identity, color, sibling_model, t.model)), plug(Context::Right(identity, grandparent, color,
                                                                   sibling_model, up_model), t.model));
                                        rewrite(Context::Right(identity, grandparent, color,
                                                               sibling_model, up_model), c.model);
                                        close();
                                    }
                                    let { sibling: s, up: u } = unfold(c);
                                    step_until(loop(0).back_edge);
                                    let { sibling: beside, up: above } = unfold(u);
                                    let { left: beside_left, right: beside_right } = unfold(beside);
                                    have separate(memory(node->__rb_parent_color),
                                                 memory(parent->rb_right->__rb_parent_color)) by { close(); }
                                    have address(node) != address(parent->rb_right) by deduce(
                                        separate(memory(node->__rb_parent_color),
                                                     memory(parent->rb_right->__rb_parent_color))
                                    );
                                    have parent != 0 implies (node == parent->rb_right
                                            or address(node) != address(parent->rb_right)) by { close(); }
                                    let other = fold(rb_at(parent->rb_right, parent), {
                                        model: RbTree::Node(s_identity, s_color, s_left, s_right),
                                        left: beside_left, right: beside_right
                                    });
                                    let next = fold(ctx_at(node, parent, root), {
                                        model: Context::Left(up_identity, up_grandparent, up_color,
                                                       up_sibling, up_up),
                                        sibling: other, up: above
                                    });
                                    let lifted = fold(rb_at(node, parent), {
                                        model: RbTree::Node(identity, color, sibling_model, t.model),
                                        left: s, right: t
                                    });
                                },
                            }
                        },
                        Context::Right(up_identity, up_grandparent, up_color, up_sibling, up_up) => {
                            finish();
                            have plug(up_model,
                                      RbTree::Node(identity, color, sibling_model, t.model))
                                == plug(old(c.model), old(t.model)) by {
                                reveal(plug(Context::Right(identity, grandparent, color,
                                                           sibling_model, up_model), t.model));
                                rewrite(plug(up_model,
                                             RbTree::Node(identity, color, sibling_model, t.model)), plug(Context::Right(identity, grandparent, color,
                                                           sibling_model, up_model), t.model));
                                rewrite(Context::Right(identity, grandparent, color,
                                                       sibling_model, up_model), c.model);
                                close();
                            }
                            let { sibling: s, up: u } = unfold(c);
                            step_until(loop(0).back_edge);
                            let { sibling: beside, up: above } = unfold(u);
                            have parent != 0 implies (node == parent->rb_right
                                    or address(node) != address(parent->rb_right)) by { close(); }
                            let next = fold(ctx_at(node, parent, root), {
                                model: Context::Right(up_identity, up_grandparent, up_color,
                                               up_sibling, up_up),
                                sibling: beside, up: above
                            });
                            let lifted = fold(rb_at(node, parent), {
                                model: RbTree::Node(identity, color, sibling_model, t.model),
                                left: s, right: t
                            });
                        },
                    }
                },
            }
        }
    }
    match t.model {
        RbTree::Empty => { close(); },
        RbTree::Node(identity, color, left_model, right_model) => {
            let { left: l, right: r } = unfold(t);
            step();
            close();
        },
    }
}
```

```expect
pass
```
