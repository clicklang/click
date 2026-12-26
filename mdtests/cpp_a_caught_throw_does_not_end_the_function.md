# A caught throw does not end the function

A proof about the function's exit has no place after a throw that a `catch` around
the loop takes. Ignoring it would accept `have false`.

```cpp filename=f.cpp function=f profile=scalar_int32
int f(int* p, unsigned int n) {
	try {
		*p = 1;
		while (n != 0u) {
			*p = 1;
			throw 7;
		}
	} catch (int c) {
		*p = 1;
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
            have false by close();
            close();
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
fail: takes an exception its body throws
```
