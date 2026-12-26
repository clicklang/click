# An exit folds no unit it holds apart

Two separate units are the `2 of w(0)` returned, so no `b(0)` is spent on more.

```c filename=an_exit_folds_no_unit_it_holds_apart.c
void g(void) {}
```

```click
verifying "an_exit_folds_no_unit_it_holds_apart.c";
resource b(k: int32) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
    owns q[0..1];
}
resource w(k: int32) { owns b(k); }
void g() {
    consumes b(0);
    consumes b(0);
    consumes w(0);
    consumes w(0);
    produces 2 of w(0);
    produces 2 of b(0);
}
```

```expect
pass
```
