# A closer composes two calls' Integer results through a parameter read at entry

`run` returns `add_one(add_one(value))`. After both calls, `close()` must
chain the two `to_integer` result facts into `to_integer(value + 2)`. The
signed-interval plan reads `value` at entry, by its local binding, and spells
the plan's facts as `at(entry, to_integer(..))` observations. The closer
instantiates the composition theorems with that parameter and states those
observations natively, so the proof closes within the smart budget without an
explicit `have` for the composed sum. `c_static_function.md` is the same
program with explicit intermediate steps.

```c filename=c_static_function.c
static int add_one(int value);
static int calls = 0;

static const int *same(const int *pointer) {
    return pointer;
}

static int add_one(int value) {
    return value + 1;
}

int32 run(int32 value) {
    return add_one(add_one(value));
}
```

```click
verifying "c_static_function.c";

int32 add_one(int32 value) {
    requires value < 100;
    ensures to_integer(result) == to_integer(value + 1);
}

int32 run(int32 value) {
    requires value < 99;
    ensures to_integer(result) == to_integer(value + 2);
} by {
    let { result: r } = step();
    have to_integer(value + 1) <= to_integer(99);
    have r < 100 by { deduce(to_integer(r) == to_integer(value + 1), to_integer(value + 1) <= 99); }
    step();
    step();
    close();
}
```

```expect
pass
```
