# Caught call outcomes rejoin inside loop maintenance

Both sides of the call reach the decrement in the same iteration. The
thrown arm can name the payload. Both arms establish a common fact and
the continuation uses it before executing the decrement once.

```cpp filename=caller.cpp function=caller profile=scalar_int32
int helper(bool should_throw) {
    if (should_throw) { throw 7; }
    return 7;
}
int caller(int n, bool should_throw) {
    while (n > 0) {
        try { helper(should_throw); }
        catch (int caught) { }
        n = n - 1;
    }
    return n;
}
```

```click
verifying "caller.cpp";

predicate positive(n: int32) { n > 0 }

int32 helper(bool should_throw) throws int32 {
    ensures result == 7;
    exceptional ensures exception == 7;
}

int32 caller(int32 n, bool should_throw) {
    requires n >= 0;
    ensures result == 0;
} by {
    loop {
        invariant n >= 0;
        decreases n;
        maintain by {
            outcomes ensuring { fact positive(n); } {
                returned => {
                    have positive(n) by { reveal(positive(n)); close(); }
                }
                threw(error) => {
                    have error == 7;
                    step();
                    have positive(n) by { reveal(positive(n)); close(); }
                }
            }
            have positive(n);
            step();
        }
    }
    step();
    close();
}
```

```expect
pass
```
