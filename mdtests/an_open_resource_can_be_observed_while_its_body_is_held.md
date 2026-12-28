# An open resource can be observed while its body is held

Nothing has taken the body of `one(s)` or written it, so observing it inside its
own scope still states its fact.

```c filename=an_open_resource_can_be_observed_while_its_body_is_held.c
void hide(int *p) { }
void two(int *p) { *p = 2; }
void back(int *p) { *p = 1; }
int f(int *s) { int a; a = *s; return a; }
```

```click
verifying "an_open_resource_can_be_observed_while_its_body_is_held.c";
resource one(p: int32*) { owns *p; fact *p == 1; }
resource held(p: int32*) { owns *p; }
void hide(int32* p) { consumes *p; produces held(p); } by { fold(held(p)); step_until(function.exit); close(); }
void two(int32* p) { owns held(p); } by { unfold(held(p)); step(); fold(held(p)); step_until(function.exit); close(); }
void back(int32* p) { consumes held(p); produces *p; ensures *p == 1; } by { unfold(held(p)); step(); step_until(function.exit); close(); }
int32 f(int32* s) { owns one(s); ensures result == 1; } by { step(); with (one(s)) { observe(one(s)); step(); } step_until(function.exit); close(); }
```

```expect
pass
```
