# t

```c filename=t.c
void put(int *p); void take(int *p); void nop(void); void poke(int *p);
void g(int *p) { poke(p); }
```

```click
verifying "t.c";
resource cell(p: int32*) { owns *p; }
abstract resource held(p: int32*);
extern void put(int32* p) { moves_in cell(p); produces held(p); }
extern void take(int32* p) { consumes held(p); moves_out cell(p); }
extern void nop() { ensures true; }
extern void poke(int32* p) { owns held(p); }
void g(int32* p) { requires *p == 5; owns held(p); ensures *p == 5; } by { step(); step_until(function.exit); close(); }
```
