# `old(c.model)` in a loop invariant after `c` was folded into another instance

`count_down` consumes `c` and hands back a wrapper that owns it. The proof
folds the wrapper before the loop, and the loop's invariant relates the
wrapper's model to the model `c` had at function entry.

`old(c.model)` reads there. A loop clause reads `old(name.field)` through the
instance of that name in the loop's entry state. After the fold, `c` is a
child of `w` and the loop does not hold it, but a binder keeps naming the
value it was bound to after the proof stops holding it: `c` names the
instance as it was folded, whose model nothing changed since function entry.
The neighbouring [positive](loop_invariant_binds_model_from_a_folded_parent.md)
names the same model through a match on the held wrapper instead.

A descent that pushes its entry context under a new frame has exactly this
shape. The unchanged Linux `rb_next` folds `ctx_at(node->rb_right)` over the
entry context and then walks left, and the walk's invariant has to relate the
frames it pushed to the context the function was given
([`rb_next.md`](rb_next.md)).

```c filename=count_down.c
struct node { int32 shade; };

int32 count_down(struct node* p, int32 n) {
    while (n > 0)
        n = n - 1;
    return 0;
}
```

```click
verifying "count_down.c";

spec enum Cell {
    Missing,
    Present(struct node*),
}

spec enum Wrap { Wrap(Cell) }

resource cell_at(p: struct node*) {
    field model: Cell;
    match model {
        Cell::Missing => { fact p == 0; },
        Cell::Present(identity) => {
            owns identity->shade;
            fact p != 0;
            fact p == identity;
        },
    }
}

resource wrap_at(p: struct node*) {
    field model: Wrap;
    match model {
        Wrap::Wrap(inner_model) => {
            owns inner: cell_at(p);
            fact inner.model == inner_model;
        },
    }
}

int32 count_down(struct node* p, int32 n) {
    requires n >= 0;
    consumes c: cell_at(p);
    produces w: wrap_at(p);
    ensures w.model == Wrap::Wrap(old(c.model));
} by {
    let w = fold(wrap_at(p), { model: Wrap::Wrap(old(c.model)), inner: c });
    loop {
        decreases n;
        owns w: wrap_at(p);
        invariant n >= 0;
        invariant w.model == Wrap::Wrap(old(c.model));
    }
}
```

```expect
pass
```
