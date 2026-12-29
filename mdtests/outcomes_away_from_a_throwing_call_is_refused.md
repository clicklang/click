# `outcomes` away from a throwing call is refused at `outcomes`

The frontier is at `x = 1`, which cannot throw. The refusal names the
`outcomes`, not the tactic before it, and says what it needs.

```cpp filename=f.cpp function=f profile=scalar_int32
int h(bool t) {
	if (t) { throw 7; }
	return 0;
}
int f(bool t) {
	int x = 0;
	x = 1;
	try {
		h(t);
	} catch (int e) {
		x = 1;
	}
	return x;
}
```

```click
verifying "f.cpp";
int32 h(bool t) throws int32 {
    ensures not t;
    exceptional ensures t;
}
int32 f(bool t) {
    ensures result == 1;
} by {
    step();
    outcomes {
        returned => {
            step_until(function.exit);
            close();
        }
        threw(e) => {
            step_until(function.exit);
            close();
        }
    }
}
```

```expect
fail: `outcomes` requires a maybe-throwing call at the execution frontier
```
