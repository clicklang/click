# A loop may free each element through a helper

Each pass leaves `a[i]` in a freed block and does not clear it. The next pass
reads another element, whose block it owns. The contract of `free_node` tells
the loop which cell each pass leaves freed.

```c filename=t.c
#include <stdlib.h>
void free_node(int *p) { free(p); }
void f(int **a, int n) {
    for (int i = 0; i < n; i++) {
        free_node(a[i]);
    }
}
```

```click
verifying "t.c";

resource slot(pp: int32**) {
    owns *pp;
    owns allocation(*pp, 4);
    owns **pp;
}

spec enum Links { Nil, Cons(Links) }

resource slots(a: int32**, i: int32, n: int32) {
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

resource done(a: int32**, i: int32) {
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

void free_node(int32* p) {
    consumes allocation(p, 4);
    consumes *p;
}

void f(int32** a, int32 n) {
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
