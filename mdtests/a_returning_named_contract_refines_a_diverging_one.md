# a contract that returns refines a `diverges` one

A `step` that satisfies `Calm` always returns, so it also satisfies `Spinner`,
which states the same clauses and only admits that a call may not return.
`run` calls it under `Spinner` and is marked, and so is `outer`, which calls
`run`.

```c filename=a_returning_named_contract_refines_a_diverging_one.c
int32 run(int32 (*step)(int32), int32 x) {
    int32 result;
    result = step(x);
    return result;
}

int32 outer(int32 (*step)(int32), int32 x) {
    int32 result;
    result = run(step, x);
    return result;
}
```

```click
verifying "a_returning_named_contract_refines_a_diverging_one.c";

contract int32 Spinner(int32 x) diverges {
    ensures result == 1;
}

contract int32 Calm(int32 x) {
    ensures result == 1;
}

int32 run(int32 (*step)(int32), int32 x) diverges {
    requires Spinner(step);
    ensures result == 1;
}

int32 outer(int32 (*step)(int32), int32 x) diverges {
    requires Calm(step);
    ensures result == 1;
}
```

```expect
pass
```
