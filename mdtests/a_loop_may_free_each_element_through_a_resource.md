# A loop may free each element through a resource

`free_node` consumes `blk(p)`, which owns the object and the data it points to.
Holding `blk(a[i])` folded shows that `a[i]` is live, though another pass left
its own element freed.

```c filename=t.c
#include <stdlib.h>
struct obj {
    int *data;
    int len;
};
void free_node(struct obj *p) { free(p->data); free(p); }
void f(struct obj **a, int n) {
    for (int i = 0; i < n; i++) {
        free_node(a[i]);
    }
}
```

```click
verifying "t.c";

resource blk(p: struct obj*) {
    owns allocation(p, sizeof(struct obj));
    owns *p;
    owns allocation(p->data, 4);
    owns *(p->data);
}

resource slot(pp: struct obj**) {
    owns *pp;
    owns blk(*pp);
}

spec enum Links { Nil, Cons(Links) }

resource slots(a: struct obj**, i: int32, n: int32) {
    field model: Links;
    match model {
        Links::Nil => { fact i == n; },
        Links::Cons(rest_model) => {
            fact i < n;
            owns slot(a + i);
            owns rest: slots(a, i + 1, n);
            fact rest.model == rest_model;
        },
    }
}

resource done(a: struct obj**, i: int32) {
    field model: Links;
    match model {
        Links::Nil => { fact i == 0; },
        Links::Cons(before_model) => {
            fact 0 < i;
            owns *(a + (i - 1));
            owns before: done(a, i - 1);
            fact before.model == before_model;
        },
    }
}

void free_node(struct obj* p) {
    consumes blk(p);
} by {
    unfold(blk(p));
    step_until(function.exit);
}

void f(struct obj** a, int32 n) {
    requires 0 <= n and n <= 1000;
    consumes x: slots(a, 0, n);
    produces d: done(a, n);
} by {
    step_until(loop(0).entry);
    let d = fold(done(a, i), { model: Links::Nil });
    loop {
        owns x: slots(a, i, n);
        owns d: done(a, i);
        invariant 0 <= i and i <= n;
        decreases n - i;
        initialize by close();
        maintain by {
            match x.model {
                Links::Nil => { unfold(x); close(); },
                Links::Cons(rest_model) => {
                    let { rest: r } = unfold(x);
                    unfold(slot(a + i));
                    step();
                    step();
                    let e = fold(done(a, i), { model: Links::Cons(d.model), before: d });
                    step_until(loop(0).back_edge);
                },
            }
        }
    }
    match x.model {
        Links::Nil => { unfold(x); step_until(function.exit); },
        Links::Cons(rest_model) => { unfold(x); close(); },
    }
}
```

```expect
pass
```
