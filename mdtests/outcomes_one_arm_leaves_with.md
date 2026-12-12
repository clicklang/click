# One caught outcome leaves a resource scope through an early return

The other arm checks the interface, uses its fact inside the scope, and
restores the resource before continuing outside.

```cpp filename=caller.cpp function=caller profile=scalar_int32
int helper(bool should_throw) {
    if (should_throw) { throw 7; }
    return 7;
}

int caller(bool should_throw) {
    try { helper(should_throw); }
    catch (int caught) { return caught; }
    return 7;
}
```

```click
verifying "caller.cpp";

resource token() { field tag: int32; }
predicate ordinary_path() { true }

int32 helper(bool should_throw) throws int32 {
    ensures result == 7;
    exceptional ensures exception == 7;
}

int32 caller(bool should_throw) {
    owns r: token();
    ensures result == 7;
} by {
    with(r) {
        outcomes ensuring { fact ordinary_path(); } {
            returned => {
                have ordinary_path() by { reveal(ordinary_path()); close(); }
            }
            threw => { finish(); step(); }
        }
        have ordinary_path() by close();
    }
    step();
}
```

```expect
pass
```
