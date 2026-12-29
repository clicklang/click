# An open resource does not restate a fact a call changed in a piece

`hide` takes `s[0]` out of the open body and `back` returns it as 2, beside
`s[1]`. The body is whole again there, so `r(s)` can be observed, but it does not
state `s[0] == 1` again: a call changed that cell, and `run` returns 2.

```c filename=an_open_resource_does_not_restate_a_fact_a_call_changed_in_a_piece.c
void hide(int *p) { }
void back(int *p) { p[0] = 2; }
int f(int *s) { hide(s); back(s); int a = s[0]; s[0] = 1; return a; }
int run(void) { int x[2]; x[0] = 1; x[1] = 1; int a = f(x); return a; }
```

```click
verifying "an_open_resource_does_not_restate_a_fact_a_call_changed_in_a_piece.c";
resource r(p: int32*) {
    owns p[0..2];
    fact *p == 1;
}
resource part(p: int32*) { owns p[0..1]; }
void hide(int32* p) { consumes p[0..1]; produces part(p); } by { fold(part(p)); step_until(function.exit); close(); }
void back(int32* p) { consumes part(p); produces p[0..1]; ensures p[0] == 2; } by { unfold(part(p)); step(); step_until(function.exit); close(); }
int32 f(int32* s) { owns r(s); ensures result == 1; } by {
    with (r(s)) {
        step();
        step();
        observe(r(s));
        step();
        step();
        step();
        step();
    }
    step_until(function.exit);
    close();
}
int32 run() { ensures result == 1; } by {
    step();
    step();
    step();
    fold(r(x));
    step();
    step();
    unfold(r(x));
    step_until(function.exit);
    close();
}
```

```expect
fail: `ensures result == 1` failed
```
