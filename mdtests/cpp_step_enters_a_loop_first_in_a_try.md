# `step()` enters a loop first in a try body

`try` runs no statement of its own, so a loop written first in its body is
the next thing the frontier runs. Stepping runs its test and
then its body, and the handler still catches a throw from the body.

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
    ensures not t implies *p == 1;
    ensures t implies *p == 3;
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
pass
```
