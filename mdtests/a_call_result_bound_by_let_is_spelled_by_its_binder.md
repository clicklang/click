# A call result bound by `let` is spelled by its binder

`f` divides by what `g` returns, and `g` only promises a non-negative
result, so the division's definedness obligation, that the divisor is not
zero, is not proved. The proof binds `g`'s result with
`let { result: r } = step(g);`. The obligation names the divisor by that
binder, `r`, ahead of the call that minted it, because a name the proof
chose is the one its author reads and can restate.

```c filename=call_divisor_bound.c
int g(void);
int f(void)
{
	return 100 / g();
}
```

```click
extern int32 g() {
    ensures result >= 0;
}
verifying "call_divisor_bound.c";
int32 f() {
    ensures result >= 0;
} by {
    let { result: r } = step(g);
    step();
    close();
}
```

```expect
fail: unproved obligation: `r != 0`
```
