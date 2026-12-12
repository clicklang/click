# A constructor's contract that does not own a field is refused by name

`Setter`'s constructor initializes `done`, but its contract owns only the
`cell_value` it consumes and produces, not `this->done`. A native
constructor's contract owns each field of the object it constructs, so the
contract is refused, naming the field it must own.

```cpp filename=ctor_unowned_field.cpp function=caller profile=normal_only
struct Cell { int value; };
struct Setter { int done; Setter(Cell* c) noexcept : done(1) { c->value = 1; } };
int caller(Cell* cell) noexcept { Setter setter(cell); return setter.done; }
```

```click
verifying "ctor_unowned_field.cpp";
resource cell_value(p: Cell*) {
    field value: int32;
    owns *p;
    fact p->value == value;
}
Setter::Setter(Cell* c) {
    consumes before: cell_value(c);
    produces after: cell_value(c);
    ensures after.value == 1;
} by {
    unfold(before);
    step_until(function.exit);
    let after = fold(cell_value(c), { value: 1 });
}

int32 caller(Cell* cell) {
    consumes before: cell_value(cell);
    produces after: cell_value(cell);
    ensures after.value == 1;
} by {
    step();
    have after.value == 1 by close();
    step_until(function.exit);
}
```

```expect
fail: `Setter::Setter`'s contract does not own `this->done`
```
