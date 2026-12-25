# A global taken in one arm is not read after the branch

One arm gives `s` away and never gets it back, so the read after the arms join
needs an owner or a view of `s`.

```c filename=t.c
int s;
int t;
void unlock(void);
int f(int n)
{
	if (n) {
		unlock();
	} else {
		t = 2;
	}
	return s;
}
```

```click
verifying "t.c" as file;
extern void unlock() {
    consumes file::s;
}
int32 f(int32 n) {
    consumes file::s;
    owns file::t;
} by {
    branch ensuring {
        owns file::t;
    } {
        true => {
            step();
        }
        false => {
            step();
        }
    }
    step_until(function.exit);
    close();
}
```

```expect
fail: missing resource fact `views s[0..1]`
```
