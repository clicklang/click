# A loop binder that ends ambiguous at the back edge names its candidates

The loop binder `a` names the function's one `tag(0)` instance at the loop
head. The body unfolds it and folds two new `tag(0)` instances, `x` and `y`,
so at the back edge nothing says which of them `a` names again. The join
refuses it and names both candidates by their proof binders.

```c filename=loop_binder_rejects_ambiguous_back_edge.c
int32 spin(int32 n) {
    int32 i;
    i = 0;
    while (i < n) {
        i = i + 1;
    }
    return i;
}
```

```click
verifying "loop_binder_rejects_ambiguous_back_edge.c";

resource tag(k: int32) {
    field mark: int32;
}

int32 spin(int32 n) {
    requires n >= 0;
    owns a: tag(0);
    ensures a.mark == old(a.mark);
} by {
    step();
    step();
    loop {
        owns a: tag(0);
        invariant i >= 0;
        invariant i <= n;

        initialize by close();
        maintain by {
            step();
            unfold(a);
            let x = fold(tag(0), { mark: 1 });
            let y = fold(tag(0), { mark: 2 });
        }
    }
    step();
    close();
}
```

```expect
fail: loop state join: loop binder `a` matches 2 owned `tag` instances at its arguments; a loop binder must name exactly one (`x`, `y`). Use the intended enclosing binder
```
