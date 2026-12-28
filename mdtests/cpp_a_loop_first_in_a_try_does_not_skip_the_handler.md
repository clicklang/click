# A loop first in a try body does not skip the handler

`try` runs no statement of its own, so a loop written first in its body is
the next thing the frontier runs. When the loop's call throws, `*p` is `3`.

```cpp filename=f.cpp function=f profile=scalar_int32
int h(bool t) {
	if (t) { throw 7; }
	return 0;
}
int f(int* p, bool t) {
	try {
		while (*p < 1) {
			h(t);
			*p = 1;
		}
	} catch (int e) {
		*p = 3;
	}
	return 0;
}
```

```click
verifying "f.cpp";
int32 h(bool t) throws int32 {
    ensures not t;
    exceptional ensures t;
}
int32 f(int32* p, bool t) {
    owns *p;
    requires *p == 0;
    ensures *p == 1;
} by {
    loop {
        invariant 0 <= *p and *p <= 1;
        decreases 1 - *p;
        maintain by {
            outcomes {
                returned => {
                    step();
                    close();
                }
                threw(e) => { }
            }
        }
        otherwise {
            finish();
            have *p == 1 by close();
            step_until(function.exit);
            close();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: *p == 1
```
