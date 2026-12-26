# A throw in a loop reaches the handler around it

The call may throw out of the loop, and the `catch` around the loop goes on from
there. That path is the one the proof follows after the loop; `otherwise` proves
the path on which the test is false. `f` never throws, so it declares nothing.

```cpp filename=f.cpp function=f profile=scalar_int32
int h(bool t) {
	if (t) { throw 7; }
	return 0;
}
int f(int* p, unsigned int n, bool t) {
	try {
		*p = 1;
		while (n != 0u) {
			h(t);
			*p = 2;
			n = n - 1u;
			*p = 1;
		}
	} catch (int c) {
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
int32 f(int32* p, uint32 n, bool t) {
    owns *p;
    ensures *p == 1 or *p == 3;
    ensures not t implies *p == 1;
} by {
    step();
    loop {
        invariant *p == 1;
        decreases n;
        initialize by close();
        maintain by {
            outcomes {
                returned => {
                    step();
                    step();
                    step();
                    close();
                }
                threw(e) => { }
            }
        }
        otherwise {
            finish();
            step();
            close();
        }
    }
    have t by close();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
