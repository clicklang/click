# C++ two-guard cleanup on a caught cross-call exception

Probe for the control-flow demo: two `Restore` guards over two distinct
cells, constructed inside a `try`, then a helper call that either returns
normally or throws `int`. Both guards must be destroyed in reverse
construction order before the caller observes the cells, on the normal path
and before the handler observes them on the exceptional path. The guard shape
is copied unchanged from `cpp_one_guard_unwind.md` so that guard count is the
only new variable; only the second guard and the separation between the two
cells are new.

```cpp filename=guarded2.cpp function=guarded2 profile=scalar_int32
struct Restore {
    int* pointer;
    int saved;

    explicit Restore(int* slot) noexcept : pointer(slot), saved(*slot) {
        *pointer = 9;
    }

    ~Restore() noexcept { *pointer = saved; }
};

int helper(bool should_throw) {
    if (should_throw) { throw 7; }
    return 5;
}

int guarded2(int& first_cell, int& second_cell, bool should_throw) {
    try {
        Restore first(&first_cell);
        Restore second(&second_cell);
        helper(should_throw);
    } catch (int caught) {
        return first_cell;
    }
    return first_cell;
}
```

```click
verifying "guarded2.cpp";

Restore::Restore(int32* slot) {
    owns this->pointer;
    owns this->saved;
    owns slot[0..1];
    ensures this->pointer == slot;
    ensures this->saved == old(slot[0]);
    ensures slot[0] == 9;
    ensures separate(memory(*this), memory(this->pointer[0..1]));
} by {
    step_until(function.exit);
    close();
}

Restore::~Restore() {
    requires separate(memory(*this), memory(this->pointer[0..1]));
    owns this->pointer;
    owns this->saved;
    owns this->pointer[0..1];
    ensures this->pointer == old(this->pointer);
    ensures this->saved == old(this->saved);
    ensures this->pointer[0] == old(this->saved);
} by {
    step_until(function.exit);
    close();
}

int32 helper(bool should_throw) throws int32 {
    ensures result == 5;
    exceptional ensures exception == 7;
}

int32 guarded2(int32& first_cell, int32& second_cell, bool should_throw) {
    owns first_cell;
    owns second_cell;
    requires separate(memory(first_cell), memory(second_cell));
    ensures result == old(first_cell);
    ensures first_cell == old(first_cell);
    ensures second_cell == old(second_cell);
} by {
    step();
    step();
    step();
    step();
    outcomes {
        returned => {
            have separate(memory(first), memory(second));
            have first.pointer == &first_cell;
            have first.saved == old(first_cell);
            mark before_second_destructor;
            step();
            have second_cell == old(second_cell);
            have separate(memory(first), memory(second_cell)) by { close(); }
            have separate(memory(first), memory(second) * memory(second_cell)) by { close(); }
            have contains(
                memory((second as (int32 *))[0..2]) * memory((second as (int32 *))[2..4]) * memory(second_cell),
                call(5).footprint
            ) by { close(); }
            have separate(memory(first),
                memory((second as (int32 *))[0..2]) * memory((second as (int32 *))[2..4]) * memory(second_cell)
            ) by { close(); }
            have separate(memory(first.pointer), call(5).footprint) by { close(); }
            have first.pointer == at(before_second_destructor, first.pointer) by {
                preserve(memory(first.pointer), call(5));
            }
            have separate(memory((first as (int32 *))[2..3]), call(5).footprint) by { close(); }
            have first.saved == at(before_second_destructor, first.saved) by {
                preserve(memory((first as (int32 *))[2..3]), call(5));
            }
            step_until(function.exit);
            have first_cell == old(first_cell);
            close();
        }
        threw => {
            have separate(memory(first), memory(second));
            have first.pointer == &first_cell;
            have first.saved == old(first_cell);
            mark before_second_unwind;
            step();
            have second_cell == old(second_cell);
            have separate(memory(first), memory(second_cell)) by { close(); }
            have separate(memory(first), memory(second) * memory(second_cell)) by { close(); }
            have contains(
                memory((second as (int32 *))[0..2]) * memory((second as (int32 *))[2..4]) * memory(second_cell),
                region(7).footprint
            ) by { close(); }
            have separate(memory(first),
                memory((second as (int32 *))[0..2]) * memory((second as (int32 *))[2..4]) * memory(second_cell)
            ) by { close(); }
            have separate(memory(first.pointer), region(7).footprint) by { close(); }
            have first.pointer == at(before_second_unwind, first.pointer) by {
                preserve(memory(first.pointer), region(7));
            }
            have separate(memory((first as (int32 *))[2..3]), region(7).footprint) by { close(); }
            have first.saved == at(before_second_unwind, first.saved) by {
                preserve(memory((first as (int32 *))[2..3]), region(7));
            }
            step_until(function.exit);
            have first_cell == old(first_cell);
            close();
        }
    }
}
```

```expect
pass
```
