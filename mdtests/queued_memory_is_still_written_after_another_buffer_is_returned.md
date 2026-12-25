# Queued memory is still written after another buffer is returned

`enqueue` takes `x` in a named resource, `buffer` returns unwritten memory, and
`dequeue` hands `x` back in the resource, which holds written memory.

```c filename=t.c
void enqueue(int *d);
void dequeue(int *d);
int *buffer(void);
int f(void)
{
	int x = 1;
	enqueue(&x);
	buffer();
	dequeue(&x);
	return x;
}
```

```click
verifying "t.c";
resource item(d: int32*) {
    owns d[0..1];
}
extern void enqueue(int32* d) {
    consumes item(d);
}
extern void dequeue(int32* d) {
    produces item(d);
}
extern int32* buffer() {
    produces uninitialized(result[0..1]);
}
int32 f() {
    ensures result == result;
} by {
    step();
    step();
    fold(item(&x));
    step_until(call(dequeue, 0).entry);
    step();
    unfold(item(&x));
    step_until(function.exit);
    close();
}
```

```expect
pass
```
