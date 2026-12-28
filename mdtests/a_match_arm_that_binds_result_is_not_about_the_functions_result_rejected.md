# A match arm that binds `result` hides the function's result

The arm's `result` is the payload, 2.

```c filename=run.c
int g(int n) { return 1; }
```

```click
verifying "run.c";

spec enum Maybe { None, Some(int32) }

int32 g(int32 n) {
    ensures match Maybe::Some(2) { Maybe::None => 0, Maybe::Some(result) => result } == 1;
}
```

```expect
fail: failed for
```
