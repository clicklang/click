```c filename=t.c
struct w { int v; int n; };
void put(int *p); void take(int *p);
void bump(int *p);
int go(struct w b, int *p) { bump(p); return b.n; }
```
```click
verifying "t.c";
abstract resource held(p: int32*);
extern void bump(int32* p) { owns held(p); }
int32 go(struct w b, int32* p) { owns held(p); ensures result == b.n; }
```
