# A loop body may open a folded `uninitialized` clause

Opening `cell(d)` records its bytes as unwritten. Folding it again leaves only a
resource that claims nothing about them, as at the loop head.

```c filename=a_loop_body_may_open_a_folded_uninitialized_clause.c
void use(int *d);
void f(int *d) {
    int i;
    i = 0;
    while (i < 3) {
        use(d);
        i = i + 1;
    }
}
```

```click
verifying "a_loop_body_may_open_a_folded_uninitialized_clause.c";

resource cell(d: int32*) {
    owns uninitialized(d[0..1]);
}

extern void use(int32* d) {
    owns uninitialized(d[0..1]);
}

void f(int32* d) {
    owns cell(d);
} by {
    step();
    step();
    loop l {
        decreases 3 - to_integer(i);
        invariant 0 <= i and i <= 3;
        owns cell(d);
        initialize by close();
        maintain by {
            unfold(cell(d));
            step();
            fold(cell(d));
            step();
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
pass
```
