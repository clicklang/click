# t

```c filename=t.c
void put(int *p); void take(int *p); void nop(void); void poke(int *p);
void bump(int *p) { take(p); *p = 7; put(p); }
int go(int *p, int *q) { *q = 3; put(p); bump(p); take(p); return *q; }
```

```click
verifying "t.c";
resource cell(p: int32*) { owns *p; }
abstract resource held(p: int32*);
extern void put(int32* p) { moves_in cell(p); produces held(p); }
extern void take(int32* p) { consumes held(p); moves_out cell(p); }
extern void nop() { ensures true; }
extern void poke(int32* p) { owns held(p); }
void bump(int32* p) { owns held(p); } by { step(); unfold(cell(p)); step(); fold(cell(p)); step(); step_until(function.exit); close(); }
int32 go(int32* p, int32* q) { owns *p; owns *q; ensures result == 3; } by { have separate(memory(p[0..1]), memory(q[0..1])); step(); fold(cell(p)); step(); step(); step(); unfold(cell(p)); step_until(function.exit); close(); }
```
