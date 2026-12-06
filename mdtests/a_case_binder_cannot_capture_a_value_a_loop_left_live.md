# A case binder cannot capture a value a loop left live

The loop body's `match t.model` binds `rest`, and the loop leaves `t.model`
holding that binder's value. The later `match c.model` binds a new `Chain`
payload `ch`, unrelated to `t.model`. A case binder is fresh against every
value the proof can name, so `ch == t.model` is not provable.
`mdtests/a_case_binder_after_a_loop_stays_fresh_in_any_field.md` is the same
proof with `ch` in another field position.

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
spec enum Path { Top, Step(Chain, struct Node*, Path), }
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
        Path::Step(ch, identity, before) => {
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
                    let frame = fold(path(p->next), { model: Path::Step(Chain::Node(identity, Chain::Empty), identity, c.model), up: c });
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
        Path::Step(ch, identity, before) => {
            have ch == t.model by close();
            close();
        },
    }
}
```
```expect
fail: could not establish `ch == t.model`
```
