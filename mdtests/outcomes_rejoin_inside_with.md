# Caught call outcomes rejoin inside a resource scope

Both arms use one open resource scope. The shared continuation retains their
common fact, and the scope restores the original resource before the return.

```cpp filename=caller.cpp function=caller profile=scalar_int32
int helper(bool should_throw) {
    if (should_throw) { throw 7; }
    return 7;
}

int caller(bool should_throw) {
    try { helper(should_throw); }
    catch (int caught) { }
    return 7;
}
```

```click
verifying "caller.cpp";

resource token() { field tag: int32; }
predicate checked_call() { true }
predicate common_fact() { true }

int32 helper(bool should_throw) throws int32 {
    ensures result == 7;
    exceptional ensures exception == 7;
}

int32 caller(bool should_throw) {
    owns r: token();
    ensures result == 7;
} by {
    with(r) {
        outcomes ensuring { fact checked_call(); } {
            returned => {
                have checked_call() by { reveal(checked_call()); close(); }
                have common_fact() by { reveal(common_fact()); close(); }
            }
            threw => {
                step();
                have checked_call() by { reveal(checked_call()); close(); }
                have common_fact() by { reveal(common_fact()); close(); }
            }
        }
        have common_fact() by close();
    }
    have common_fact() by close();
    step();
    close();
}
```

```expect
pass
```
