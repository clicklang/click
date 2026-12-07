# A shadowed binder names its earlier value

`shadowed(k, name)` is the value `name` named just before its `k`-th latest
binding. Here `make` is a tactic, so no program point names the value its
first application mints. After `m` is bound again, `shadowed(1, m).total`
still names that first value: the one `consume` read.

```c filename=shadowed_binder_value.c
void noop() { }
int consume() { return 0; }
void user() {
    noop();
    consume();
}
```

```click
verifying "shadowed_binder_value.c";

resource account() {
    field total: Integer;
}

tactic make() {
    produces a: account();
    ensures a.total == 0;
} by {
    let a = fold(account(), { total: 0 });
}

void noop() {
    ensures 1 == 1;
}

int32 consume() {
    consumes model: account();
    requires model.total == 0;
    ensures to_integer(result) == old(model.total);
}

void user() {
    produces m: account();
    ensures 1 == 1;
} by {
    step();
    let { a: m } = make();
    step(consume, { model: m });
    let { a: m } = make();
    have to_integer(statement(1).result) == shadowed(1, m).total by close();
    have shadowed(1, m).total == 0 by close();
    step();
    close();
}
```

```expect
pass
```
