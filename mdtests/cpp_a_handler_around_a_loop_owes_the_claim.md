# A handler around a loop owes the claim

The proof follows the throw into the handler, which leaves `*p` at 5.
`mdtests/cpp_a_throw_in_a_loop_reaches_the_handler_around_it.md` is a true claim.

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
int32 f(int32* p, uint32 n) {
    owns *p;
    ensures *p == 1;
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
        otherwise {
            finish();
            step();
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: ensures *p == 1
```
