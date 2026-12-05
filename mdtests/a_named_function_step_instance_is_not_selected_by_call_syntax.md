# A named-function step's instance is not selected by call syntax

`let { first: a } = step(split_cells)` takes the call's arguments from the
frontier. The instance it produces records the values that call took as its
resource arguments, and the proof names it only by its binder, `a`. No name is
bound for those arguments, so a selector by call syntax, `cell(left).value`,
does not select it, even though `left` is what the caller passed. The
refusal says to use the binder name, `a.value`.

```c filename=split_cells.c
void split_cells(int32* left, int32* right) {
    left[0] = 1;
    right[0] = 2;
}

void caller(int32* left, int32* right) {
    split_cells(left, right);
}
```

```click
resource cell(p: int32*) {
    field value: int32;
    owns p[0..1];
    fact p[0] == value;
}

verifying "split_cells.c";

void split_cells(int32* left, int32* right) {
    consumes left[0..1];
    consumes right[0..1];
    produces first: cell(left);
    produces second: cell(right);
    ensures first.value == 1;
    ensures second.value == 2;
} by {
    step_until(function.exit);
    let first = fold(cell(left), { value: 1 });
    let second = fold(cell(right), { value: 2 });
    close();
}

void caller(int32* left, int32* right) {
    consumes left[0..1];
    consumes right[0..1];
    produces a: cell(left);
    produces b: cell(right);
    ensures a.value == 1;
    ensures b.value == 2;
} by {
    let { first: a, second: b } = step(split_cells);
    have cell(left).value == 1;
    step();
    close();
}
```

```expect
fail: an instance of `cell` a step produced took its arguments from the call, so select it by its binder name
```
