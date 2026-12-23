# an `executes` theorem cannot drop a contract's `diverges` marker

The theorem runs `callback` under `Spinner`, which admits a call that never
returns, and concludes `Calm`, which promises that a call returns.

```c filename=diverges_named_contract_theorem_cannot_drop_the_marker.c
int32 run(int32 (*step)(int32), int32 x) {
    int32 result;
    result = step(x);
    return result;
}
```

```click
verifying "diverges_named_contract_theorem_cannot_drop_the_marker.c";

contract int32 Spinner(int32 x) diverges {
    ensures result == 1;
}

contract int32 Calm(int32 x) {
    ensures result == 1;
}

theorem calm(callback: int32 (*)(int32))
    executes callback(int32 x)
{
    requires Spinner(callback);
    ensures Calm(callback) by {
        step(Spinner);
        close();
    }
}

int32 run(int32 (*step)(int32), int32 x) {
    requires Calm(step);
    ensures result == 1;
}
```

```expect
fail: the named contract `Spinner` is declared `diverges`, so the call through `callback` may not return
```
