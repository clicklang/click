# a `diverges` contract does not refine one that returns

`Spinner` and `Calm` state the same clauses, but only `Calm` promises that a
call returns. `outer` holds a `step` that satisfies `Spinner`, which admits an
implementation that runs forever, so it cannot lend `step` where `run` needs
`Calm`. Otherwise `run` and `outer` would both be certified to return.

```c filename=diverges_named_contract_does_not_refine_a_returning_one.c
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
verifying "diverges_named_contract_does_not_refine_a_returning_one.c";

contract int32 Spinner(int32 x) diverges {
    ensures result == 1;
}

contract int32 Calm(int32 x) {
    ensures result == 1;
}

int32 run(int32 (*step)(int32), int32 x) {
    requires Calm(step);
    ensures result == 1;
}

int32 outer(int32 (*step)(int32), int32 x) {
    requires Spinner(step);
    ensures result == 1;
}
```

```expect
fail: precondition clause 1 of `run`
```
