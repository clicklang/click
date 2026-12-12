# A shadowed tactic-minted value is not spelled at a C point

`make` is a tactic: its application runs no C statement, so no program point
names the value it mints, even though the proof stands at `statement(1).entry`
when it runs. After `m` is bound again, the first value has no visible name,
and the facts about it stay unraised rather than being spelled
`at(statement(1).entry, m.total)`.

```c filename=shadowed_tactic_value.c
void noop() { }
int consume() { return 0; }
void user() {
    noop();
    consume();
}
```

```click
verifying "shadowed_tactic_value.c";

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
    have to_integer(statement(1).result) == 0 by close();
    step();
    close();
}
```

```expect
pass
```
