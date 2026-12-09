# An unnamed resource's witness can be bound after return

```c filename=unnamed_witness_after_return.c
struct holder { int* target; };
void keep(struct holder* h) {}
```

```click
resource holder_of(h: struct holder*) {
    owns *h;
    let cell: int32* where h->target == cell;
}

verifying "unnamed_witness_after_return.c";

void keep(struct holder* h) {
    requires h != 0;
    consumes holder_of(h);
    produces *h;
} by {
    step_until(function.exit);
    let { cell: p } = unfold(holder_of(h));
    have h->target == p by close();
    close();
}
```

```expect
pass
```
