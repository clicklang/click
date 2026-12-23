# A `let` that binds `result` hides the function's result

The bound `result` is 2, whatever `g` returns.

```c filename=run.c
int g(int n) { return 1; }
```

```click
verifying "run.c";

int32 g(int32 n) { ensures let result = 2; result == 1; }
```

```expect
fail: left side evaluated to 2, right side evaluated to 1
```
