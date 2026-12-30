# Unfolding a local through a returned pointer does not write it

`id` returns the address of the unwritten local `a`. Unfolding `buf(q)` names
`q[1]`, which is still the unwritten `a[1]`.

```c filename=t.c
unsigned char *id(unsigned char *q);
int f(void)
{
	unsigned char a[4];
	unsigned char *q = id(a);
	return q[1];
}
```

```click
resource buf(q: uint8*) { owns uninitialized(q[0..4]); }
verifying "t.c";
extern uint8* id(uint8* q) {
    ensures result == q;
}
int32 f() {
    ensures result == result;
} by {
    step();
    step();
    step();
    step();
    fold(buf(q));
    unfold(buf(q));
}
```

```expect
fail: read of uninitialized storage
```
