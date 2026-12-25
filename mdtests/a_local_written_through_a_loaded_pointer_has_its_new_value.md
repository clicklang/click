# A local written through a loaded pointer has its new value

The control for
[a_call_updates_a_local_through_a_pointer_only_its_contract_loads.md](a_call_updates_a_local_through_a_pointer_only_its_contract_loads.md):
the same program verifies with the value it returns.

```c filename=p.c
void touch(int *p) {
    *p = 6;
}

void set_through(int **o, int v) {
    **o = v;
}

int f(void) {
    int x = 5;
    int y = 2;
    int *p = &y;
    touch(&x);
    set_through(&p, 5);
    return y;
}
```

```click
verifying "p.c";

resource cells(p: int32*, n: int32) {
    if n > 0 {
        owns *p;
        owns cells(p + 1, n - 1);
    }
}

void touch(int32* p) {
    owns cells(p, 1);
} by {
    unfold(cells(p, 1));
    step();
    fold(cells(p, 1));
    step_until(function.exit);
    close();
}

void set_through(int32** o, int32 v) {
    views *o;
    owns **o;
    ensures **o == v;
}

int32 f() {
    ensures result == 5;
} by {
    step_until(statement(3).entry);
    fold(cells(&x + 1, 0));
    fold(cells(&x, 1));
    step();
    unfold(cells(&x, 1));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
