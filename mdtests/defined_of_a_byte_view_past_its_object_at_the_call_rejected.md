# A byte view past its object is refused at the call

```c filename=run.c
int gx;
int f(int *y, int i) { return 0; }
int top(void) { return f(&gx, 5); }
```

```click
verifying "run.c";

int32 f(int32* y, int32 i) {
    requires defined((y as (uint8*)) + i);
    ensures result == 0;
}

int32 top() { ensures result == 0; }
```

```expect
fail: defined(
```
