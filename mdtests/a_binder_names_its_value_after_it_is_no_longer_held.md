# A binder names its value after the proof stops holding it

A value is immutable, so a binder keeps naming the instance it was bound to
after `unfold` opens it or a call consumes it. `keep_tag` hands `r` back with
a new `tag`; after `unfold(r)`, `r.tag` still names that value. `consume`
takes `m`; after the call, `m.total` still names the value `make` gave it,
which the call's result is equal to. Neither value is spelled at a program
point: a tactic application runs no C statement.

```c filename=named_after_release.c
void noop() { }
int consume() { return 0; }
void opened() { }
void consumed() {
    noop();
    consume();
}
```

```click
verifying "named_after_release.c";

resource leaf() { field tag: int32; }

resource account() {
    field total: Integer;
}

tactic keep_tag() {
    owns slot: leaf();
    ensures slot.tag == old(slot.tag);
} by { have slot.tag == old(slot.tag) by close(); }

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

void opened() {
    owns r: leaf();
    ensures r.tag == old(r.tag);
} by {
    keep_tag({ slot: r });
    unfold(r);
    have r.tag == old(r.tag) by close();
    fold(r);
}

void consumed() {
    ensures 1 == 1;
} by {
    step();
    let { a: m } = make();
    step(consume, { model: m });
    have to_integer(statement(1).result) == m.total by close();
    step();
    close();
}
```

```expect
pass
```
