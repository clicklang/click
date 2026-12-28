# A global given back by a call is read

`unlock` takes the resource that owns `s` and `lock` returns it, so `top` holds `s`
again. `t` was never taken and needs no clause.

```c filename=t.c
int s;
int t;
void unlock(void);
void lock(void);
int top(void)
{
	unlock();
	int before = t;
	lock();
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
int32 top() {
    owns guarded();
} by {
    step();
    step();
    step();
    step();
    unfold(guarded());
    step();
    fold(guarded());
    step_until(function.exit);
}
```

```expect
pass
```
