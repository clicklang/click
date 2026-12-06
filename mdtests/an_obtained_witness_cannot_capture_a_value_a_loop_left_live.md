# An obtained witness cannot capture a value a loop left live

The loop body obtains `k` and folds it into `c.model`. The do-while loop's
exit state keeps that model, but not the body's facts about `k`. After the
loop, `obtain` names a new witness `w` with `w == 9`, unrelated to the `k`
the model holds, so the arm's `n` (equal to `k`) is not provably 9. Each
witness of a verification session is issued once: a later one is fresh
against values whose facts are gone, not only against the facts in scope.
`mdtests/a_case_binder_cannot_capture_a_value_a_loop_left_live.md` is the
same hazard for `match` case binders.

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
spec enum Path { Top, Step(int32, struct Node*, Path), }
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
        Path::Step(n, identity, before) => {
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
                    have exists (z: int32) { z > 3 } by { witness(4); close(); }
                    let k = obtain(exists (z: int32) { z > 3 });
                    let frame = fold(path(p->next), { model: Path::Step(k, identity, c.model), up: c });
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
    have exists (z: int32) { z == 9 } by { witness(9); close(); }
    let w = obtain(exists (z: int32) { z == 9 });
    match c.model {
        Path::Top => { close(); },
        Path::Step(n, identity, before) => {
            have n == 9 by close();
            close();
        },
    }
}
```
```expect
fail: could not establish `n == 9`
```
