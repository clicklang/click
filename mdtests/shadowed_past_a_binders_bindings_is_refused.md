# `shadowed` past a binder's bindings is refused

`m` is bound with a new value once after its first binding, so only
`shadowed(1, m)` names an earlier value; `shadowed(2, m)` names none.

```c filename=shadowed_too_deep.c
void noop() { }
int consume() { return 0; }
void user() {
    noop();
    consume();
}
```

```click
verifying "shadowed_too_deep.c";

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
    have shadowed(2, m).total == 0 by close();
    step();
    close();
}
```

```expect
fail: `m` has been bound to a new value only 1 time(s) here; `shadowed(2, m)` needs 2
```
