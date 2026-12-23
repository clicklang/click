# A contract `let` cannot take the name `result`

The contract already binds `result` to the value the function returns, as it
binds its parameters. The clause was read about that value instead of the 2.

```c filename=run.c
int g(int n) { return 1; }
```

```click
verifying "run.c";

int32 g(int32 n) { let result = 2; ensures result == 1; }
```

```expect
fail: contract `let` `result` conflicts with the result of `g`
```
