# A call result's definedness obligation is spelled by its call

`f` divides by what `g` returns. `g` only promises a non-negative result, so
the division's definedness obligation, that the divisor is not zero, is not
proved. The divisor is `g`'s result, which lives only in the running
statement: no local holds it. The obligation names it where it was
introduced, by its call, `statement(0).call(g, 0).result`, so the goal shown
is the obligation itself and `have` can state it.

```c filename=call_divisor.c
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
verifying "call_divisor.c";
int32 f() {
    ensures result >= 0;
}
```

```expect
fail: unproved obligation: `statement(0).call(g, 0).result != 0`
```
