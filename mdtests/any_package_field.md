# A field supplies the instance of a generic function in a proof

```c filename=field.c
int read(int *p) { return 1; }
```

```click
verifying "field.c";

resource cells(p: int32*) {
    field items: List<int32>;
    owns *p;
}

function boxed<T: Packable>(items: List<T>) -> any {
    pack(items)
}

int32 read(int32* p) {
    owns current: cells(p);
    ensures result == 1;
    ensures type_of(current.items) == type(List<int32>);
    ensures boxed(current.items) == pack(current.items);
} by {
    step_until(function.exit);
    reveal(boxed(current.items));
    close();
}
```

```expect
pass
```
