# A returned pointer identifying a live population

The output and its authority refer to the same storage through the
contract's `result == p`. The caller can spend the returned member at
the original anchor and read the value through the result. A second
helper can return that same member to a caller through another contract.

```c filename=issue_direct.c
int32* issue(int32* p) { return p; }
int32* relay(int32* p) { return issue(p); }
int32 run() {
    int32 pool = 7;
    int32 *alias = issue(&pool);
    return *alias;
}
```

```click
authorized resource reference(p: int32*) {}
verifying "issue_direct.c";
int32* issue(int32* p) {
    owns authority(reference(p));
    requires defined(count(reference(p)) + 1);
    produces reference(result);
    ensures result == p;
} by {
    create(reference(p));
    step_until(function.exit);
}
int32* relay(int32* p) {
    owns authority(reference(p));
    requires defined(count(reference(p)) + 1);
    produces reference(result);
    ensures result == p;
} by {
    step(issue);
    step_until(function.exit);
}
int32 run() { ensures result == 7; } by {
    step(); step();
    create(authority(reference(&pool)));
    step(); step(); step();
    have alias == &pool;
    have count(reference(&pool)) == 1;
    destroy(reference(&pool));
    destroy(authority(reference(&pool)));
    step(); close();
}
```

```expect
pass
```
