# A typed match that binds `result` hides the function's result

The arm's `result` is the packed value, 2. `f(2)` was read as the value `g`
returns.

```c filename=run.c
int g(int n) { return 1; }
```

```click
verifying "run.c";

function f(k: int32) -> int32 {
    match pack(k) {
        pack<int32>(result) => result,
        _ => 0,
    }
}

int32 g(int32 n) { ensures f(2) == 1; }
```

```expect
fail: `ensures f(2) == 1` failed
```
