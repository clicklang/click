# A call is not given an abstract owner whose cell is lent

`look` returns a view of a cell `hold(p)` owns beside `tok(1)`. While that view
lives, the caller does not hold `hold(p)`, so it cannot give it to `mix`, which
may write the cell. The rule that separates an abstract owner from the views
held beside it is never asked about a view of the owner's own cells.

```c filename=t.c
void look(int *p);
void mix(int *p);

int g(int *p) {
    look(p);
    int a = *p;
    mix(p);
    return *p - a;
}
```

```click checked-only
verifying "t.c";

abstract resource tok(k: int32);

resource hold(p: int32*) {
    owns tok(1);
    owns *p;
}

extern void look(int32* p) {
    views hold(p) as src;
    produces view(*p) from src;
}

extern void mix(int32* p) {
    owns tok(2);
    owns hold(p);
}

int32 g(int32* p) {
    owns tok(2);
    owns hold(p);
    ensures result == 0;
} by {
    step();
    step();
    step();
    step();
    step();
    close();
    have result == 0 by {
        close();
    }
    close();
}

termination by {
    check_termination_local("g");
    check_termination_component("g", normal);
    check_termination_callbacks();
    close();
}
```

```expect
fail: missing resource fact `owns hold(p)`
```
