# A release's exit names the held instance the release restores

`through` lends `boxed` to `put` as a `Store&`, and `put` sets the cell
`Boxed` holds in `state` to `x`. At the binding's release exit, `state`
names the instance the release produced, so its value there is `x`.

```cpp filename=boxed.cpp function=through profile=normal_only
struct Store {
    virtual void set(int v) noexcept = 0;
};

struct Boxed : Store {
    int* slot;
    void write(int v) noexcept { *slot = v; }
    void set(int v) noexcept override { write(v); }
};

void put(Store& store, int x) noexcept {
    store.set(x);
}

void through(Boxed& boxed, int x) noexcept {
    put(boxed, x);
}
```

```click
verifying "boxed.cpp";

resource cell(p: int32*) {
    field value: int32;
    owns *p;
    fact *p == value;
}
class Store {
    function held(this) -> int32;
}
extern void Store::set(int v) {
    ensures held(this) == v;
}
class Boxed : Store {
    resource state: cell(this->slot);
    function held(this) -> int32 { state.value }
}
void Boxed::write(int v) {
    consumes before: cell(this->slot);
    produces after: cell(this->slot);
    ensures after.value == v;
    ensures defined(this->slot);
} by {
    unfold(before);
    step_until(function.exit);
    let after = fold(cell(this->slot), { value: v });
}
void Boxed::set(int v) {
}
void put(Store& store, int x) {
    ensures held(store) == x;
}
void through(Boxed& boxed, int x) {
    owns boxed;
    owns state: cell(boxed.slot);
    ensures state.value == x;
} by {
    step_until(function.exit);
    have at(call(put, 0).argument(0).binding.release.exit, state.value) == x;
}
```

```expect
pass
```
