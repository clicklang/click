# a `diverges` contract of a field needs the caller to say so

The contract is a fact about `ops->step`, not about a parameter. The call
through the field is made under `Spinner`, which admits an implementation that
never returns, so `run` may not return either and must be marked.

```c filename=field.c
struct ops {
    int32 (*step)(int32);
};

int32 run(struct ops* ops, int32 x) {
    int32 result;
    result = ops->step(x);
    return result;
}
```

```click
verifying "field.c";

contract int32 Spinner(int32 x) diverges {
    ensures result == 1;
}

int32 run(struct ops* ops, int32 x) {
    views ops->step;
    requires Spinner(ops->step);
    ensures result == 1;
}
```

```expect
fail: the named contract `Spinner` is declared `diverges`, so the call through `ops->step` may not return; declare `run` `diverges` too
```
