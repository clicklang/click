# a callback that makes no pointer call may go to an external function

`apply` calls `one`, which returns, so `run` returns too.

```c filename=termination_external_calls_a_returning_callback.c
int apply(int (*step)(int), int x);

int one(int x) {
    return 1;
}

int run(int x) {
    return apply(one, x);
}
```

```click
verifying "termination_external_calls_a_returning_callback.c";

contract int32 Step(int32 x) {
    ensures result == 1;
}

extern int32 apply(int32 (*step)(int32), int32 x) {
    requires Step(step);
    ensures result == 1;
}

int32 one(int32 x) {
    ensures result == 1;
}

int32 run(int32 x) {
    ensures result == 1;
}
```

```expect
pass
```
