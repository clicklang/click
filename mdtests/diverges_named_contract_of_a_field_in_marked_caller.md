# a `diverges` contract of a field verifies in a caller that says so

The contract is a fact about `ops->step`, not about a parameter. The call
through the field is made under `Spinner`, which admits an implementation that
never returns, so `run` is marked, and the marker is justified.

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

int32 run(struct ops* ops, int32 x) diverges {
    views ops->step;
    requires Spinner(ops->step);
    ensures result == 1;
}
```

```expect
pass
```
