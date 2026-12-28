# A global taken and returned in one arm is read after the branch

Only one arm gives `s` away, and it gets it back. The arms still join, and the
interface's `guarded()` owns the `s` that is read.

```c filename=t.c
int s;
int t;
void lock(void);
void unlock(void);
int f(int n)
{
	if (n) {
		unlock();
		lock();
	} else {
		t = 2;
	}
	return s;
}
```

```click
verifying "t.c" as file;
resource guarded() {
    owns file::s;
}
extern void unlock() {
    consumes guarded();
}
extern void lock() {
    produces guarded();
}
int32 f(int32 n) {
    owns guarded();
    owns file::t;
} by {
    branch ensuring {
        owns guarded();
        owns file::t;
    } {
        true => {
            step();
            step();
        }
        false => {
            step();
        }
    }
    unfold(guarded());
    step_until(function.exit);
    fold(guarded());
    close();
}
```

```expect
pass
```
