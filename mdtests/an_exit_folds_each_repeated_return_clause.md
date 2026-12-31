# An exit folds each repeated return clause

Each `produces w(0)` needs a unit of its own.

```c filename=an_exit_folds_each_repeated_return_clause.c
void g(void) {}
```

```click
verifying "an_exit_folds_each_repeated_return_clause.c";
resource b(k: int32) {
    let q: int32* where 0 == 0;
    owns allocation(q, 4);
    owns q[0..1];
}
resource w(k: int32) { owns b(k); }
void g() {
    consumes b(0);
    consumes b(0);
    produces w(0);
    produces w(0);
}
```

```expect
pass
```
