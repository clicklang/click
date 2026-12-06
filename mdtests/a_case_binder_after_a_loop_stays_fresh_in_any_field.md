# A case binder after a loop stays fresh in any field

The control for
`mdtests/a_case_binder_cannot_capture_a_value_a_loop_left_live.md`: the same
proof with the `Chain` payload in the second field. Before case binders were
allocated fresh by construction, only the first-field position reused the
loop's binder; both positions are refused alike.

```c filename=walk.c
struct Node { struct Node *next; };
void walk(struct Node *p, int *marker) {
    do { p = p->next; } while (p);
    *marker = 7;
}
```
```click
verifying "walk.c";
spec enum Chain { Empty, Node(struct Node*, Chain), }
spec enum Path { Top, Step(struct Node*, Chain, Path), }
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
        Path::Step(identity, ch, before) => {
            owns identity->next;
            owns up: path(identity);
            fact identity != 0;
            fact identity->next == p;
            fact up.model == before;
        },
    }
}
void walk(struct Node* p, int32* marker) {
    consumes t: list(p);
    owns marker[0];
    requires p != 0;
    produces whole: path(0);
    produces empty: list(0);
    ensures whole.model == Path::Top;
    ensures marker[0] == 7;
} by {
    let c = fold(path(p), { model: Path::Top });
    loop {
        owns t: list(p);
        owns c: path(p);
        decreases t;
        invariant p != 0;
        initialize by close();
        maintain by {
            match t.model {
                Chain::Empty => { unfold(t); close(); },
                Chain::Node(identity, rest) => {
                    let { tail: next } = unfold(t);
                    let frame = fold(path(p->next), { model: Path::Step(identity, Chain::Node(identity, Chain::Empty), c.model), up: c });
                    step();
                    if p == 0 {
                    } else {
                    }
                },
            }
        }
        otherwise {
            have p == 0 by close();
        }
    }
    match c.model {
        Path::Top => { close(); },
        Path::Step(identity, ch, before) => {
            have ch == t.model by close();
            close();
        },
    }
}
```
```expect
fail: could not establish `ch == t.model`
```
