# A copyable key still has one permission

The caller can copy the integer. The callback consumes its token, so
the proof cannot also return that token to the caller.

```click
abstract resource token<T: Copy>();

contract int32 Spend() {
    consumes token<Integer>();
    ensures result == 1;
}

contract int32 Keep() {
    owns token<Integer>();
    ensures result == 1;
}

theorem duplicate(callback: int32 (*)()) executes callback() {
    requires Spend(callback);
    ensures Keep(callback) by {
        step(Spend);
        close();
    }
}
```

```expect
fail: missing resource fact `owns token<Integer>()`
```
