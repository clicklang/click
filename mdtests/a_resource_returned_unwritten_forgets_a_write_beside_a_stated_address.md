# A resource returned unwritten forgets a write beside a stated address

`hold(s)` owns `s->p[0..2]`, and `s->p + 1 == q` puts `*q` in it. `w` hands those
bytes back unwritten, so the earlier write to `*q` no longer counts.

```c filename=t.c
struct S { int *p; int *q; };
int *w(struct S *s);
int f(struct S *s, int *q)
{
	*q = 1;
	int *r = w(s);
	return *q;
}
```

```click
verifying "t.c";
resource hold(s: struct S*) {
    owns s->p;
    owns s->p[0..2];
}
extern int32* w(struct S* s) {
    consumes hold(s);
    produces s->p;
    produces uninitialized(result[0..2]);
    ensures result == old(s->p);
}
int32 f(struct S* s, int32* q) {
    consumes s->p;
    consumes s->p[0..1];
    consumes *q;
    requires s->p + 1 == q;
    ensures result == result;
} by {
    step();
    fold(hold(s));
    step_until(function.exit);
}
```

```expect
fail: read of uninitialized storage
```
