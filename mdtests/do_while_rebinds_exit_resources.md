# A do-while exports its rebound resource-model fields

The empty proof arms rejoin before the loop test. The implicit tail must split on
the read of `p->next` selected before the assignment and replay both successors.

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
                    let frame = fold(path(p->next), { model: Path::Step(identity, c.model), up: c });
                    step();
                    if p == 0 {
                    } else {
                    }
                },
            }
        }
    }
    have c.model != Path::Top by close();
    match c.model {
        Path::Top => { close(); },
        Path::Step(identity, before) => { step_until(function.exit); close(); },
    }
}
```
```expect
pass
```
