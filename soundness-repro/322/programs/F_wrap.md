# t

```c filename=t.c
void put(int *p); void take(int *p); void nop(void); void poke(int *p);
void bump(int *p) { take(p); *p = 7; put(p); }
void bump2(int *p) { bump(p); }
int go(int *p) { *p = 5; put(p); bump2(p); take(p); return *p; }
```

```click
verifying "t.c";
resource cell(p: int32*) { owns *p; }
abstract resource held(p: int32*);
extern void put(int32* p) { moves_in cell(p); produces held(p); }
extern void take(int32* p) { consumes held(p); moves_out cell(p); }
extern void nop() { ensures true; }
extern void poke(int32* p) { owns held(p); }
resource box(p: int32*) { owns held(p); }
void bump(int32* p) { owns held(p); } by { step(); unfold(cell(p)); step(); fold(cell(p)); step(); step_until(function.exit); close(); }
void bump2(int32* p) { owns box(p); } by { unfold(box(p)); step(); fold(box(p)); step_until(function.exit); close(); }
int32 go(int32* p) { owns *p; ensures result == 5; } by { step(); fold(cell(p)); step(); fold(box(p)); step(); unfold(box(p)); step(); unfold(cell(p)); step_until(function.exit); close(); }
```
