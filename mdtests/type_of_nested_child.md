# A projected child retains its instantiated type arguments

The packet's child wraps an option. Opening that child has to yield the
ticket for a second option, even though the helper never names either
constructor in its output.

```c filename=type_of_nested_child.c
void unpack(void) {}
int deliver(void) { unpack(); return 1; }
```

```click
verifying "type_of_nested_child.c";

abstract resource ticket<A>();
resource envelope<U>() {
    field serial: Integer;
    owns ticket<Option<U>>();
}
resource packet<T>() {
    field count: Integer;
    owns inner: envelope<Option<T>>();
    fact inner.serial == count;
}

void unpack() {
    consumes wrapped: packet<int>();
    produces item: type_of(wrapped.inner);
} by {
    let { inner: item } = unfold(wrapped);
    step_until(function.exit);
    close();
}

int deliver() {
    consumes parcel: packet<int32>();
    produces ticket<Option<Option<int32>>>();
    ensures result == 1;
} by {
    let { item: contents } = step(unpack, { wrapped: parcel });
    unfold(contents);
    step();
    close();
}
```

```expect
pass
```
