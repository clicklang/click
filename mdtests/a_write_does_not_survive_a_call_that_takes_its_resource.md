# A write does not survive a call that takes its resource

`w` may leave the bytes of `bufu(q)` unwritten, so the store before the call says
nothing about the read after it.

```c filename=t.c
struct r { int *data; int start; }; void w(struct r *o); int f(struct r *o) { o->data[1] = 3; w(o); return o->data[1]; }
```

```click
verifying "t.c";
resource st(o: struct r*) { owns *o; owns uninitialized(o->data[0..4]); }
resource pl(o: struct r*) { owns *o; owns o->data[0..4]; }
resource bufu(q: int32*) { owns uninitialized(q[0..4]); }
resource bufp(q: int32*) { owns q[0..4]; }
extern void w(struct r* o) { owns st(o); ensures o->data == old(o->data); }
int32 f(struct r* o) { owns st(o); ensures result == result; } by { unfold(st(o)); step(); fold(st(o)); step(); unfold(st(o)); step(); fold(st(o)); close(); }
```

```expect
fail: read of uninitialized storage
```
