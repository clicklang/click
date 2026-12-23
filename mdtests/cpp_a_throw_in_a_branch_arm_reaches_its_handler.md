# A `throw` in a `branch` arm reaches its handler

The handler around the arm catches the exception, so `f` returns 1 and no
exception reaches its caller. Treating the arm's `throw` as uncaught would leave
the claim about `result` with nothing to prove.
`mdtests/cpp_a_finished_arm_throws_to_its_handler.md` is the true claim.

```cpp filename=caught.cpp function=f profile=scalar_int32
int f(int p) {
    int x = 0;
    try {
        x = 3;
        if (p != 0) { throw 1; }
    }
    catch (int caught) { return caught; }
    return 2;
}
```

```click
verifying "caught.cpp";

int32 f(int32 p) throws int32 {
    ensures p != 0 implies result == 5;
    exceptional ensures true;
} by {
    step();
    step();
    branch {
        true => { step(); close(); }
        false => { finish(); step_until(function.exit); close(); }
    }
}
```

```expect
fail: this statement leaves the `branch` arm
```
