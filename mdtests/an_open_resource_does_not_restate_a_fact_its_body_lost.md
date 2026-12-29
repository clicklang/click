# An open resource does not restate a fact its body lost

`hide` takes the open body of `one(s)` and `two` breaks its fact. `one(s)` stays
listed while its scope is open, but observing it there would restate `*s == 1`.

```c filename=an_open_resource_does_not_restate_a_fact_its_body_lost.c
void hide(int *p) { }
void two(int *p) { *p = 2; }
void back(int *p) { *p = 1; }
int f(int *s) { int a; hide(s); two(s); a = *s; back(s); return a; }
```

```click
verifying "an_open_resource_does_not_restate_a_fact_its_body_lost.c";
resource one(p: int32*) { owns *p; fact *p == 1; }
resource held(p: int32*) { owns *p; }
void hide(int32* p) { consumes *p; produces held(p); } by { fold(held(p)); step_until(function.exit); close(); }
void two(int32* p) { owns held(p); } by { unfold(held(p)); step(); fold(held(p)); step_until(function.exit); close(); }
void back(int32* p) { consumes held(p); produces *p; ensures *p == 1; } by { unfold(held(p)); step(); step_until(function.exit); close(); }
int32 f(int32* s) { owns one(s); ensures result == 1; } by { step(); with (one(s)) { step(); step(); observe(one(s)); step(); step(); } step_until(function.exit); close(); }
```

```expect
fail: its body is not held here
```
