# t

```c filename=t.c
void put(int *p); void take(int *p); void poke(int *p); void mix(int *p, int *q);
void bump(int *p) { take(p); *p = 7; put(p); }
void b2(int *p) { bump(p); }
int go(int *p) { *p = 5; put(p); b2(p); take(p); return *p; }
```

```click
verifying "t.c";
resource cell(p: int32*) { owns *p; }
abstract resource held(p: int32*);
resource box(p: int32*) { owns held(p); }
resource box2(p: int32*) { owns box(p); }
extern void put(int32* p) { moves_in cell(p); produces held(p); }
extern void take(int32* p) { consumes held(p); moves_out cell(p); }
extern void poke(int32* p) { owns held(p); }
extern void mix(int32* p, int32* q) { owns held(p); moves_in cell(q); produces held(q); }
void bump(int32* p) { owns held(p); } by { step(); unfold(cell(p)); step(); fold(cell(p)); step(); step_until(function.exit); close(); }
void b2(int32* p) { owns box2(p); } by { unfold(box2(p)); unfold(box(p)); step(); fold(box(p)); fold(box2(p)); step_until(function.exit); close(); }
int32 go(int32* p) { owns *p; ensures result == 5; } by { step(); fold(cell(p)); step(); fold(box(p)); fold(box2(p)); step(); unfold(box2(p)); unfold(box(p)); step(); unfold(cell(p)); step_until(function.exit); close(); }
```
