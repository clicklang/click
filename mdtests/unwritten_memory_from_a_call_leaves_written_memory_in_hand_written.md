# Unwritten memory from a call leaves written memory in hand written

`fresh` returns unwritten memory that nothing places. `x` was taken and handed
back before that call, and `y` was never taken, so neither can be that memory.

```c filename=t.c
void take(int *d);
void give(int *d);
int *fresh(void);
int f(void)
{
	int x = 1;
	int y = 2;
	take(&x);
	give(&x);
	fresh();
	return x == y;
}
```

```click
verifying "t.c";
extern void take(int32* d) {
    consumes d[0..1];
}
extern void give(int32* d) {
    produces d[0..1];
}
extern int32* fresh() {
    produces uninitialized(result[0..1]);
}
int32 f() {
    ensures result == result;
}
```

```expect
pass
```
