# A quantifier that binds `result` hides the function's result

The clause says that every `int32` is 1. It was proved by reading the bound
`result` as the value `g` returns.

```c filename=run.c
int g(int n) { return 1; }
```

```click
verifying "run.c";

int32 g(int32 n) { ensures forall (result: int32) { result == 1 }; }
```

```expect
fail: unclosed goal: forall (result: int32) { result == 1 }
```
