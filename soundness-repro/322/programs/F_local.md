# t

```c filename=t.c
void put(int *p); void take(int *p); void nop(void); void poke(int *p);
void bump(int *p) { take(p); *p = 7; put(p); }
int go(void) { int x = 5; put(&x); bump(&x); take(&x); return x; }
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
int32 go() { ensures result == 5; } by { step(); step(); fold(cell(&x)); step(); step(); step(); unfold(cell(&x)); step_until(function.exit); close(); }
```
