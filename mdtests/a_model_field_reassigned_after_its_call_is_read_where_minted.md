# A model field reassigned after its call is read where the call minted it

`create()` mints `model.total`, and the caller's `have` records a fact about
that value. `bump()` keeps the same instance and assigns its field, so after
the second step the bare `model.total` names the new value. The old value is
spelled at the point that names its mint, `at(statement(0).exit, model.total)`,
which lowers back to the value `create()` minted.

```c filename=model_field_reassigned.c
void create() { }
void bump() { }
void user() {
    create();
    bump();
}
```

```click
verifying "model_field_reassigned.c";

resource account() {
    field total: Integer;
}

void create() {
    produces model: account();
    ensures model.total >= 0;
} by {
    step_until(function.exit);
    let model = fold(account(), { total: 0 });
    close();
}

void bump() {
    owns model: account();
    ensures model.total == old(model.total) + 1;
} by {
    unfold(model);
    step_until(function.exit);
    let model = fold(account(), { total: old(model.total) + 1 });
    close();
}

void user() {
    produces model: account();
    ensures model.total >= 1;
} by {
    let { model: model } = step(create);
    have model.total >= 0;
    step(bump, { model: model });
    step();
    close();
}
```

```expect
pass
```
