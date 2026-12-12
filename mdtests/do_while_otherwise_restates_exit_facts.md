# A do-while restates its exit facts about the loop's binders in `otherwise`

A `do ... while` reads its guard after the body, so its guard-false exit is
the end of a body path. Facts the body states there about its own match
binders (`identity`, `rest`) are not exported, because the proof after the
loop cannot name those values. That includes the invariant's instance for the
refolded `frame` and `next`. The `otherwise` block runs at that exit, where
`c` and `t` name the rebound instances. It restates the invariant about them,
and the restated fact is what the proof after the loop uses.

This is the shape of the successor descent in
`examples/rbtree/rbtree-erase/rbtree_erase_augmented.click`. Without the
`otherwise` block, the final `have` is refused.

```c filename=walk.c
struct Node { struct Node *next; };
void walk(struct Node *p) {
    do { p = p->next; } while (p);
}
```
```click
verifying "walk.c";
spec enum Chain { Empty, Node(struct Node*, Chain), }
spec enum Path { Top, Step(struct Node*, Path), }
function glue(path: Path, rest: Chain) -> Chain
    decreases path
{
    match path {
        Path::Top => rest,
        Path::Step(identity, before) => glue(before, Chain::Node(identity, rest)),
    }
}
resource list(p: struct Node*) {
    field model: Chain;
    match model {
        Chain::Empty => { fact p == 0; },
        Chain::Node(identity, rest) => {
            owns p->next;
            owns tail: list(p->next);
            fact p != 0;
            fact p == identity;
            fact tail.model == rest;
        },
    }
}
resource path(p: struct Node*) {
    field model: Path;
    match model {
        Path::Top => { },
        Path::Step(identity, before) => {
            owns identity->next;
            owns up: path(identity);
            fact identity != 0;
            fact identity->next == p;
            fact up.model == before;
        },
    }
}
void walk(struct Node* p) {
    consumes t: list(p);
    requires p != 0;
    ensures 1 == 1;
} by {
    match t.model {
        Chain::Empty => { close(); },
        Chain::Node(first, rest0) => {
            let c = fold(path(p), { model: Path::Top });
            have glue(c.model, t.model) == Chain::Node(first, rest0) by {
                rewrite(c.model, Path::Top); reveal(glue(Path::Top, t.model)); rewrite(glue(Path::Top(), t.model), t.model); close();
            }
            loop {
                owns t: list(p);
                owns c: path(p);
                decreases t;
                invariant p != 0;
                invariant glue(c.model, t.model) == Chain::Node(first, rest0);
                initialize by close();
                otherwise {
                    have glue(c.model, t.model) == Chain::Node(first, rest0);
                }
                maintain by {
                    match t.model {
                        Chain::Empty => { unfold(t); close(); },
                        Chain::Node(identity, rest) => {
                            let { tail: next } = unfold(t);
                            have glue(Path::Step(identity, c.model), rest) == Chain::Node(first, rest0) by {
                                reveal(glue(Path::Step(identity, c.model), rest));
                                rewrite(glue(Path::Step(identity, c.model), rest), glue(c.model, Chain::Node(identity, rest)));
                                rewrite(Chain::Node(identity, rest), t.model); close();
                            }
                            let frame = fold(path(p->next), { model: Path::Step(identity, c.model), up: c });
                            step();
                            if p == 0 {
                            } else {
                            }
                        },
                    }
                }
            }
            have glue(c.model, t.model) == Chain::Node(first, rest0);
            step_until(function.exit); close();
        },
    }
}
```
```expect
pass
```
