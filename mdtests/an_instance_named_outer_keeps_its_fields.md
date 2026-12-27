# A resource instance named `outer` keeps its fields

The tactic returns a path under the caller's local name `outer`.
In this block `outer.model` reads the path's field. The same spelling
can qualify a shadowed variable when no such instance is in scope.

```c filename=path.c
void visit(void) {}
```

```click
verifying "path.c";

spec enum Frame { Top, Up(Frame), }

resource path() {
    field model: Frame;
}

tactic start() {
    produces root: path();
    ensures root.model == Frame::Top;
} by {
    let root = fold(path(), { model: Frame::Top });
}

void visit() {
    produces result_path: path();
    ensures result_path.model == Frame::Up(Frame::Top);
} by {
    let { root: outer } = start();
    have outer.model == Frame::Top;
    let result_path = fold(path(), { model: Frame::Up(outer.model) });
    unfold(outer);
    step_until(function.exit);
}
```

```expect
pass
```
