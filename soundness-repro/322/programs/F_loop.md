# t

```c filename=t.c
void put(int *p); void take(int *p); void nop(void); void poke(int *p);
void bump(int *p) { take(p); *p = 7; put(p); }
int go(int *p, int n) { *p = 5; put(p); while (n > 0) { bump(p); n = n - 1; } take(p); return *p; }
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
int32 go(int32* p, int32 n) { owns *p; ensures result == 5; } by { step(); fold(cell(p)); step(); loop { owns held(p); decreases n; } step(); unfold(cell(p)); step_until(function.exit); close(); }
```
