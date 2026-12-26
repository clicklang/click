# A rewritten pointer application keeps its value

The same rewrites as
`a_pointer_returning_function_is_rewritten_inside_an_application.md`, claiming
the other result.

```c filename=a_rewritten_pointer_application_keeps_its_value.c
struct node {
    int value;
};
```

```click
verifying "a_rewritten_pointer_application_keeps_its_value.c";

spec enum Ctx {
    Top,
    Child(struct node*),
}

function ctx_id(c: Ctx) -> struct node* {
    match c {
        Ctx::Top => 0,
        Ctx::Child(p) => p,
    }
}

function ctx_is(c: Ctx, p: struct node*) -> int32 {
    match c {
        Ctx::Top => if p == 0 { 1 } else { 0 },
        Ctx::Child(id) => if p == id { 1 } else { 0 },
    }
}

theorem ctx_is_self(c: Ctx) {
    ensures ctx_is(c, ctx_id(c)) == 0 by {
        match c {
            Ctx::Top => {
                rewrite(c, Ctx::Top);
                reveal(ctx_id(Ctx::Top));
                rewrite(ctx_id(Ctx::Top), 0);
                reveal(ctx_is(Ctx::Top, 0));
                close();
            },
            Ctx::Child(p) => {
                rewrite(c, Ctx::Child(p));
                reveal(ctx_id(Ctx::Child(p)));
                rewrite(ctx_id(Ctx::Child(p)), p);
                reveal(ctx_is(Ctx::Child(p), p));
                close();
            },
        }
    }
}
```

```expect
fail: could not establish `ctx_is(Ctx::Top(), 0) == 0`
```
