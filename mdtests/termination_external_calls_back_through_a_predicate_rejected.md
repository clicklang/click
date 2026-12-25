# an external function's callback requirement counts through a predicate

`apply` states its callback contract inside a predicate. `again` still hands
itself to a function that calls it.

```c filename=termination_external_calls_back_through_a_predicate_rejected.c
int apply(int (*step)(int), int x);

int again(int x) {
    return apply(again, x);
}
```

```click
verifying "termination_external_calls_back_through_a_predicate_rejected.c";

contract int32 Step(int32 x) {
    ensures 0 == 1;
}

predicate usable(step: int32 (*)(int32)) {
    Step(step)
}

extern int32 apply(int32 (*step)(int32), int32 x) {
    requires usable(step);
    ensures 0 == 1;
}

int32 again(int32 x) {
    ensures 0 == 1;
}
```

```expect
fail: the call to `apply` can execute a body that makes the same call again
```
