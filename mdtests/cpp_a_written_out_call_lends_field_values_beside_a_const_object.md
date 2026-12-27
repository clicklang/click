# A written-out call lends a class's fields beside a `const` object

Passing `boxed` as a `const Store&` lends `read` a view of the object and the
instance `Store::object(&boxed)`, which names the object's field values and
owns no memory. The call writes nothing through that instance, so a step with
search disabled does not ask that it be separate from the viewed object.

```cpp filename=boxed.cpp function=peek profile=normal_only
struct Store {
    virtual int get() const noexcept = 0;
};

struct Boxed : Store {
    int* slot;
    int get() const noexcept override { return *slot; }
};

int read(const Store& store) noexcept {
    int got = store.get();
    return got;
}

int peek(const Boxed& boxed) noexcept {
    int got = read(boxed);
    return got;
}
```

```click checked-only
verifying "boxed.cpp";

resource cell(p: int32*) {
    field value: int32;
    owns *p;
    fact *p == value;
}
class Store {
    function held(this) -> int32;
}
extern int Store::get() const {
    ensures result == held(this);
}
class Boxed : Store {
    resource state: cell(this->slot);
    function held(this) -> int32 { state.value }
}
int Boxed::get() const {
} by {
    unfold(state);
    step();
    let state = fold(cell(this->slot), { value: old(state.value) }) by {
        close();
    }
    have result == old(state.value) by {
        close();
    }
    have state.value == old(state.value) by {
        close();
    }
    close();
    close();
    close();
}
int read(const Store& store) {
    ensures result == held(store);
} by {
    step();
    step();
    step();
    step();
    have result == old(object_resource(store).held) by {
        close();
    }
    have object_resource(store).held == old(object_resource(store).held) by {
        close();
    }
    close();
    close();
    close();
}
int peek(const Boxed& boxed) {
    owns boxed;
    owns state: cell(boxed.slot);
    ensures result == state.value;
    ensures state.value == old(state.value);
} by {
    step();
    let { object_resource(): packed } = step(call(read, 0).argument(0).binding, { state: state }) by {
        close();
    }
    step();
    step();
    let { state: state } = step(call(read, 0).argument(0).binding.release, { object_resource(): packed });
    step();
    have result == state.value by {
        close();
    }
    have state.value == old(state.value) by {
        close();
    }
    close();
    close();
    close();
    close();
}
termination by {
    check_termination_local(read);
    check_termination_component(read, normal);
    check_termination_local(peek);
    check_termination_component(peek, normal);
    check_termination_local(Boxed::get);
    check_termination_component(Boxed::get, normal);
    check_termination_callbacks();
    close();
}
```

```expect
pass
```
