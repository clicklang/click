# a callback may not hand itself to an external function that calls it

`apply` has no body here. Its contract is honest: it returns, with the
callback's postcondition, whenever the callback does. `again` hands itself to
`apply`, so the two call each other forever.

```c filename=termination_external_calls_back_into_callback_rejected.c
int apply(int (*step)(int), int x);

int again(int x) {
    return apply(again, x);
}
```

```click
verifying "termination_external_calls_back_into_callback_rejected.c";

contract int32 Step(int32 x) {
    ensures 0 == 1;
}

extern int32 apply(int32 (*step)(int32), int32 x) {
    requires Step(step);
    ensures 0 == 1;
}

int32 again(int32 x) {
    ensures 0 == 1;
}
```

```expect
fail: the call to `apply` can execute a body that makes the same call again
```
