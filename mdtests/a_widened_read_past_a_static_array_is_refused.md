# A widened read past a static array is refused

`T + 3` points one past the end, so reading it is undefined. Dividing by a
`long` widens the element, and the `|| 0` makes the quotient a condition. This
once stopped the verifier with a panic in place of the missing-cell refusal.

```c filename=past_static.c
static const short T[3] = {1, 2, 3};
int f(void) { int v = *(T + 3) / -5L || 0; return v; }
```

```click
verifying "past_static.c";

int32 f() {
    ensures 0 == 0;
}
```

```expect
fail: is missing prerequisite
```
