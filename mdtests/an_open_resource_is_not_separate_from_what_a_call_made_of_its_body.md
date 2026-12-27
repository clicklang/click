# An open resource is not separate from what a call made of its body

Inside `with (cell(s))`, `get` takes `*s` and returns `link(r, s)`, which owns
the same cell. If `cell(s)` still counted as held beside it, `r` and `s` would
be proved different and `run` would be proved to return 0. It returns 1.

```c filename=sep.c
int *get(int *s) { return s; }
void put(int *r, int *s) { }
int differ(int *p, int *q) { return p == q; }
int f(int *s) { int *r = get(s); int a = differ(r, s); put(r, s); return a; }
int run(void) { int x = 1; int a = f(&x); return a; }
```

```click
verifying "sep.c";
resource cell(p: int32*) { owns *p; }
resource tie(r: int32*, s: int32*) { fact r == s; }
resource link(r: int32*, s: int32*) { owns *r; owns tie(r, s); }
int32* get(int32* s) { consumes *s; produces link(result, s); } by { step(); fold(tie(s, s)); fold(link(s, s)); close(); }
void put(int32* r, int32* s) { consumes link(r, s); produces *s; } by { unfold(link(r, s)); unfold(tie(r, s)); step_until(function.exit); close(); }
int32 differ(int32* p, int32* q) { requires separate(memory(*p), memory(*q)); ensures result == 0; }
int32 f(int32* s) { owns cell(s); ensures result == 0; } by { with (cell(s)) { step(); step(); step(); have separate(link(r, s), cell(s)) by { close(); } have contains(link(r, s), memory(*r)) by { close(); } have contains(cell(s), memory(*s)) by { close(); } have separate(memory(*r), memory(*s)) by { close(); } step(); step(); step(); step(); } step_until(function.exit); close(); }
int32 run() { ensures result == 0; } by { step(); step(); fold(cell(&x)); step(); step(); unfold(cell(&x)); step_until(function.exit); close(); }
```

```expect
fail: could not establish `separate(link(r, s), cell(s))`
```
