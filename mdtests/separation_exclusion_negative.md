# Ruling out a positive value still permits a negative value

```c filename=negative.c
void f(int *x, int n) {}
```

```click
verifying "negative.c";
resource pair(x: int32*) { owns x[1]; }

void f(int32* x, int32 n) {
    requires separate(pair(x), memory(*x));
    requires 0 < n implies contains(pair(x), memory(*x));
    ensures n == 0;
} by {
    have n == 0 by close();
    step_until(function.exit);
    close();
}
```

```expect
fail: could not establish `n == 0`
```
