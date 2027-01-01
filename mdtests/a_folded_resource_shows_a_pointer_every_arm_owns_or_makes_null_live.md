# A folded resource shows a pointer that every arm owns or makes null live

`kept` owns `*q` whichever arm holds. `boxed` owns it in one arm and says that `q`
is null in the other. The control is
`a_folded_resource_that_owns_a_pointer_in_one_arm_does_not_show_it_live.md`.

```c filename=t.c
#include <stdint.h>
#include <stdlib.h>
int always(int *q, int *p) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = (uintptr_t)q == (uintptr_t)n;
    free(n);
    return r;
}
int sometimes(int *q) {
    int *n = malloc(4);
    if (n == 0) {
        return 0;
    }
    int r = (uintptr_t)q == (uintptr_t)n;
    free(n);
    return r;
}
```

```click
verifying "t.c";

spec enum Shape { A, B }

resource kept(q: int32*, p: int32*) {
    field shape: Shape;
    match shape {
        Shape::A => { owns *q; },
        Shape::B => { owns *p; owns *q; },
    }
}

resource boxed(q: int32*) {
    field shape: Shape;
    match shape {
        Shape::A => { fact q == 0; },
        Shape::B => { owns *q; },
    }
}

int32 always(int32* q, int32* p) {
    owns k: kept(q, p);
    ensures result == 0 or result == 1;
} by {
    step_until(statement(1).entry);
    branch {
        true => { step_until(function.exit); close(); }
        false => { }
    }
    match k.shape {
        Shape::A => {
            unfold(k);
            step();
            have viewable(*q) by { observe(*q); }
            have contains(memory(*q), memory((q as (uint8*))[0..1])) by { close(); }
            have viewable((q as (uint8*))[0..1]) by { apply(click::separation::viewable_restrict(memory(*q), memory((q as (uint8*))[0..1]))); close(); }
            step_until(function.exit);
            let k = fold(kept(q, p), { shape: Shape::A });
            close();
        }
        Shape::B => {
            unfold(k);
            step();
            have viewable(*q) by { observe(*q); }
            have contains(memory(*q), memory((q as (uint8*))[0..1])) by { close(); }
            have viewable((q as (uint8*))[0..1]) by { apply(click::separation::viewable_restrict(memory(*q), memory((q as (uint8*))[0..1]))); close(); }
            step_until(function.exit);
            let k = fold(kept(q, p), { shape: Shape::B });
            close();
        }
    }
}

int32 sometimes(int32* q) {
    owns b: boxed(q);
    ensures result == 0 or result == 1;
} by {
    step_until(statement(1).entry);
    branch {
        true => { step_until(function.exit); close(); }
        false => { }
    }
    match b.shape {
        Shape::A => {
            unfold(b);
            step_until(function.exit);
            let b = fold(boxed(q), { shape: Shape::A });
            close();
        }
        Shape::B => {
            unfold(b);
            step();
            have viewable(*q) by { observe(*q); }
            have contains(memory(*q), memory((q as (uint8*))[0..1])) by { close(); }
            have viewable((q as (uint8*))[0..1]) by { apply(click::separation::viewable_restrict(memory(*q), memory((q as (uint8*))[0..1]))); close(); }
            step_until(function.exit);
            let b = fold(boxed(q), { shape: Shape::B });
            close();
        }
    }
}
```

```expect
pass
```
