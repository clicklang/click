# A call names the resource it hands back

`bind` produces a counter and `get` gives one back, and the proof binds
neither to a name of its own. `R.resource(name)` names the instance the call
`R` hands back by the name its callee's contract uses: `c` in `bind` and `o` in
`get`. A field is read in the state in scope, and `at` reads it at a call's
exit, before `bump` changes it.

```c filename=counter.c
void bind(int *p);
int get(int *p);
void bump(int *p);
void unbind(int *p);

int use(int *p, int *q) {
    bind(p);
    int first = get(p);
    bump(p);
    unbind(p);
    return first;
}
```

```click
verifying "counter.c";

spec enum Mode { Idle, Busy }

abstract resource Counter(p: int32*) {
    field count: int32;
    field mode: Mode;
    field total: Integer;
    owns p[0..1];
}

extern void bind(int32* p) {
    consumes p[0..1];
    produces c: Counter(p);
    ensures c.count == old(*p);
    ensures c.mode == Mode::Idle;
}

extern int32 get(int32* p) {
    owns o: Counter(p);
    ensures o.count == old(o.count);
    ensures o.mode == old(o.mode);
    ensures result == o.count;
}

extern void bump(int32* p) {
    owns c: Counter(p);
    ensures c.count == 5;
    ensures c.mode == Mode::Busy;
    ensures c.total == 7;
}

extern void unbind(int32* p) {
    consumes c: Counter(p);
}

int32 use(int32* p, int32* q) {
    consumes p[0..1];
    owns q[0..1];
    ensures result == old(p[0]);
} by {
    step();
    have statement(0).call(bind, 0).resource(c).count == old(p[0]) by close();
    have statement(0).call(bind, 0).resource(c).mode == Mode::Idle by close();
    have separate(statement(0).call(bind, 0).resource(c), memory(q[0..1])) by close();
    step_until(call(bump, 0).entry);
    have statement(1).call(get, 0).resource(o).count == old(p[0]) by close();
    step();
    have call(bump, 0).resource(c).count == 5 by close();
    have call(bump, 0).resource(c).total == 7 by close();
    have 0 <= call(bump, 0).resource(c).total + 1 by close();
    have at(call(get, 0).exit, call(get, 0).resource(o).count) == old(p[0]) by close();
    have at(call(get, 0).exit, call(get, 0).resource(o).mode) == Mode::Idle by close();
}
```

```expect
pass
```
