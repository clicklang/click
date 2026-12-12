# `byte_offset` over a call result lowers beside a match binder

A `have` that names a proof-local match binder substitutes it through the
whole proposition. `byte_offset(region(1).result, 4)` keeps a placeholder C
operand, because a recorded call result is not a C expression, as a cast or
a typed load over it does. Substitution rebuilds it around that placeholder
instead of refusing the proposition.

```c filename=a_byte_offset_over_a_call_result_beside_a_match_binder.c
struct pair {
    int32 a;
    int32 b;
};

struct pair *same(struct pair *p) {
    return p;
}

int32 second(struct pair *p) {
    struct pair *q = same(p);
    return q->b;
}
```

```click
verifying "a_byte_offset_over_a_call_result_beside_a_match_binder.c";

spec enum Slot { At(int32) }

resource cell(p: struct pair*) {
    field model: Slot;
    owns p->b;
    fact model == Slot::At(p->b);
}

struct pair *same(struct pair *p) {
    ensures result == p;
}

int32 second(struct pair *p) {
    owns c: cell(p);
    ensures c.model == Slot::At(result);
} by {
    match c.model {
        Slot::At(v) => {
            unfold(c);
            step_until(function.exit);
            have load<int32>(byte_offset(region(1).result, 4)) == v by close();
            let c = fold(cell(p), { model: Slot::At(v) });
            close();
        }
    }
}
```

```expect
pass
```
