# Argument-form unfold selects a named instance by its arguments

```c filename=unfold_names_instance.c
struct holder { int* target; };
void keep(struct holder* h, struct holder* alias) {}
void keep_marker(void) {}
```

```click
resource holder_of(h: struct holder*) {
    owns *h;
    let cell: int32* where h->target == cell;
}

resource marker() { field value: int32; }

verifying "unfold_names_instance.c";

void keep(struct holder* h, struct holder* alias) {
    requires h != 0;
    requires h == alias;
    owns r: holder_of(h);
} by {
    step_until(function.exit);
    let { cell: p } = unfold(holder_of(alias));
    have h->target == p by close();
    fold(r);
    close();
}

void keep_marker() {
    owns marker: marker();
} by {
    unfold(marker());
    fold(marker);
}
```

```expect
pass
```
