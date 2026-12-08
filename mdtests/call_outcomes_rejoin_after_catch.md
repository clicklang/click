# Caught call outcomes share a continuation

The handler and the ordinary call return both reach the statement after the
try block. Each arm establishes the same fact before the continuation.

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

predicate checked_call() { true }
predicate common_fact() { true }

int32 helper(bool should_throw) throws int32 {
    ensures result == 7;
    exceptional ensures exception == 7;
}

int32 caller(bool should_throw) {
    ensures result == 7;
} by {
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
    have common_fact();
    step();
    close();
}
```

```expect
pass
```
