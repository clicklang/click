# A subscript of an owned array member must stay in its dimension

Owning `s->m` does not own `s->m[i][1]` for every `i`: with `i == 2` the access
reaches `s->tail[1]`, which `f` changes while `row(s, i)` is folded.

```c filename=grid.c
struct S { int m[2][4]; int tail[8]; };
int h(struct S *s, int i) { return 0; }
int g(struct S *s, int i) { return s->tail[1]; }
int f(struct S *s, int i) { s->tail[1] = 0; h(s, i); s->tail[1] = 1; return g(s, i); }
```

```click
resource row(s: struct S*, i: int32) { owns s->m; fact s->m[i][1] == 0; }
verifying "grid.c";
int32 h(struct S *s, int32 i) { requires i == 2; consumes s->m; views s->tail; requires s->m[i][1] == 0; produces row(s, i); ensures result == 0; } by { fold(row(s, i)); step_until(function.exit); close(); }
int32 g(struct S *s, int32 i) { requires i == 2; owns row(s, i); views s->tail; ensures result == 0; } by { unfold(row(s, i)); step_until(function.exit); fold(row(s, i)); close(); }
int32 f(struct S *s, int32 i) { requires i == 2; consumes s->m; owns s->tail; ensures result == 0; produces row(s, i); }
```

```expect
fail: do not prove that subscript `i` is inside its dimension `0..2`
```
