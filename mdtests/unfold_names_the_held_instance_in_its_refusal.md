# Argument-form unfold explains when ownership is named

```c filename=unfold_names_instance.c
struct holder { int* target; };
void keep(struct holder* h) {}
```

```click
resource holder_of(h: struct holder*) {
    owns *h;
    let cell: int32* where h->target == cell;
}

verifying "unfold_names_instance.c";

void keep(struct holder* h) {
    requires h != 0;
    owns r: holder_of(h);
} by {
    unfold(holder_of(h));
}
```

```expect
fail: this resource is held under an instance name; use `unfold(r)`
```
