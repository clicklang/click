# Observe a named resource in a proposition proof

The nested proof projects a folded named instance, then observes the
projected memory view. The enclosing proof can cite the proved proposition
and still holds the original instance.

```c filename=observe_named_in_have.c
void keep(int *p) {}
void observe_return(int *p) {}
```

```click
verifying "observe_named_in_have.c";

resource cell(p: int32*) {
    field tag: int32;
    owns p[0..1];
    fact p[0] == tag;
}

void keep(int32* p) {
    owns c: cell(p);
    ensures viewable(p[0..1]);
} by {
    step_until(function.exit);
    have viewable(p[0..1]) by {
        observe(c);
        observe(p[0..1]);
        have p == p by close();
        close();
    }
    close();
}
void observe_return(int32* p) {
    owns c: cell(p);
    ensures viewable(p[0..1]);
} by {
    step_until(function.exit);
    observe(c);
    observe(p[0..1]);
    close();
}
```

```expect
pass
```
