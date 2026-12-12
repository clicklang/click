# One refusal gives two memory states two labels

`Guard`'s destructor produces `cell_value(this->cell)`, evaluated at its exit.
It owns `*this` and promises nothing about `this->cell`, so at `caller`'s exit
the produced instance's argument reads `guard` in the memory after the call,
not the memory after the store to `guard` that the pure facts read. The
refusal spells the pure facts and the held resources with one set of labels,
so the two memories are `<state A>` and `<state B>`, each defined once in one
legend. (Writing `cell_value(old(this->cell))` in the destructor's contract
makes the claim verify.)

```cpp filename=distinct_state_labels.cpp function=caller profile=normal_only
struct Cell { int value; };
struct Guard { Cell* cell; ~Guard() noexcept { Cell* c = cell; c->value = 1; } };
int caller(Cell* cell) noexcept { Guard guard{cell}; return 1; }
```

```click
verifying "distinct_state_labels.cpp";
resource cell_value(p: Cell*) {
    field value: int32;
    owns *p;
    fact p->value == value;
}
Guard::~Guard() {
    owns *this;
    consumes before: cell_value(this->cell);
    produces after: cell_value(this->cell);
    ensures after.value == 1;
} by {
    unfold(before);
    step_until(function.exit);
    let after = fold(cell_value(this->cell), { value: 1 });
}
int32 caller(Cell* cell) {
    consumes before: cell_value(cell);
    produces after: cell_value(cell);
    ensures after.value == 1;
} by {
    step_until(function.exit);
}
```

```expect
fail: owns cell_value(at(<state B>, guard))
```
