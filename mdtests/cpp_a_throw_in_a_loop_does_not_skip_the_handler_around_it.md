# A throw in a loop does not skip the handler around it

`f(&x, 1)` returns with `x == 5`. The exception does not leave `f`, although the
contract allows one to, so the claim about `*p` is owed after the handler.

```cpp filename=f.cpp function=f profile=scalar_int32
int f(int* p, unsigned int n) {
	try {
		*p = 1;
		while (n != 0u) {
			*p = 1;
			throw 7;
		}
	} catch (int c) {
		*p = 5;
		return 1;
	}
	return 0;
}
```

```click
verifying "f.cpp";
int32 f(int32* p, uint32 n) throws int32 {
    owns *p;
    ensures *p == 1;
    exceptional ensures *p == 1;
} by {
    step();
    loop {
        invariant *p == 1;
        decreases n;
        initialize by close();
        maintain by {
            step();
            step();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: throw to the `catch` around the loop
```
