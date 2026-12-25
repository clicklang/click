# A call updates a local no resource ever named

`touch` takes a recursive resource over the caller's memory, never `y`. The
later write reaches `y` through a pointer the contract loads, so `y` is 5.

```c filename=a_call_updates_a_local_no_resource_ever_named.c
void via(int** o, int v) { **o = v; }
void touch(int* p) { *p = 6; }
int f(int* h) { int y = 2; int* p = &y; touch(h); via(&p, 5); return y; }
```

```click
resource cells(p: int32*, n: int32) { if n > 0 { owns *p; owns cells(p + 1, n - 1); } }
verifying "a_call_updates_a_local_no_resource_ever_named.c";
void via(int32** o, int32 v) {
    views *o;
    owns **o;
    ensures **o == v;
}
void touch(int32* p) {
    owns cells(p, 1);
} by {
    unfold(cells(p, 1));
    step();
    fold(cells(p, 1));
    step_until(function.exit);
    close();
}
int32 f(int32* h) {
    owns cells(h, 1);
    ensures result == 2;
} by {
    step_until(statement(2).entry);
    step();
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures result == 2` failed
```
