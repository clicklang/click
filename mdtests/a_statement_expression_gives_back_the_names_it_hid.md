# A statement expression gives back the names it hid

The true claim beside `a_statement_expression_local_does_not_answer_for_the_global_it_hid.md`:
after the statement expression, `g` is the global again.

```c filename=statement_expression.c
int g;
int f(void) {
    g = 1;
    int r = ({ int g = 7; g + 1; });
    return r * 10 + g;
}
```

```click
verifying "statement_expression.c";

int32 f() {
    owns g;
    ensures result == 81;
}
```

```expect
pass
```
