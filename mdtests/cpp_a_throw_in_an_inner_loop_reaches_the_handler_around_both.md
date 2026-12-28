# A throw in an inner loop reaches the handler around both

The exception leaves two loops before the `catch` takes it. `f` declares no
exception, and none leaves it.

```cpp filename=f.cpp function=f profile=scalar_int32
int f(int* p, unsigned int n) {
	try {
		*p = 1;
		while (n != 0u) {
			unsigned int m = n;
			while (m != 0u) {
				m = m - 1u;
				throw 7;
			}
			n = n - 1u;
		}
	} catch (int c) {
		*p = c;
	}
	return 0;
}
```

```click
verifying "f.cpp";
int32 f(int32* p, uint32 n) {
    owns *p;
    ensures *p == 1 or *p == 7;
} by {
    step();
    loop {
        invariant *p == 1;
        decreases n;
        initialize by close();
        maintain by {
            step();
            loop {
                invariant *p == 1;
                decreases m;
                initialize by close();
                maintain by {
                    step();
                    step();
                }
            }
            step();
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
pass
```
