# An open resource does not let a cell a call took be read

`take` consumes the open body of `cell(p)` and nothing is freed. The view that
the folded `cell(p)` gave went with the body. If it stayed, the two reads
around `poke`, which may write the cell, would be proved equal.

```c filename=taken.c
void take(int *p);
void poke(int *p);
void give(int *p);
int f(int *p) { take(p); int r = *p; poke(p); int s = *p; give(p); return r == s; }
```

```click
verifying "taken.c";
abstract resource held(p: int32*);
resource cell(p: int32*) { owns *p; }
extern void take(int32* p) { consumes *p; produces held(p); }
extern void poke(int32* p) { owns held(p); }
extern void give(int32* p) { consumes held(p); produces *p; }
int32 f(int32* p) { owns cell(p); ensures result == 1; } by { with (cell(p)) { step(); step(); step(); step(); step(); step(); step(); } step_until(function.exit); close(); }
```

```expect
fail: missing resource fact `views p[0]`
```
