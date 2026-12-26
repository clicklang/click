# An ordinary resource can expose the type of a named child

The child takes just the second parameter of the wrapper. Projecting its
type tells the caller which cell the helper returns. The proof must still
unfold the wrapper to provide that cell.

```c filename=type_of_child.c
struct slot { int value; };
void unpack(int tag, struct slot *s) {}
void clear(struct slot *p) {
    unpack(17, p);
    p->value = 0;
}
```

```click
verifying "type_of_child.c";

resource cell(ptr: struct slot*) {
    field value: int32;
    owns ptr->value;
    fact ptr->value == value;
}
resource package(id: int32, ptr: struct slot*) {
    field contents: int32;
    owns element: cell(ptr);
    fact element.value == contents;
}

void unpack(int tag, struct slot *s) {
    consumes wrapped: package(tag, s);
    produces item: type_of(wrapped.element);
} by {
    let { contents: prior, element: item } = unfold(wrapped);
    step_until(function.exit);
    close();
}

void clear(struct slot *p) {
    consumes input: package(17, p);
    produces output: type_of(input.element);
} by {
    let { item: current } = step(unpack, { wrapped: input });
    unfold(current);
    step_until(function.exit);
    let output = fold(cell(p), { value: 0 });
    close();
}
```

```expect
pass
```
