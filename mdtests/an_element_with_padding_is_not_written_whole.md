# An element with padding is not wholly written

A plain clause over structs says their fields are written, not the padding between them,
so an element taken out cannot be lent as eight written bytes.

```c filename=element.c
struct s { char c; int x; };
void need(void *b);
int f(struct s *p, int *o, int n, int i) { need(p + i); return 0; }
```

```click
resource ar(p: struct s*, o: int32*, n: int32) { owns o[0..n]; forall (k: int32) where 0 <= k and k < n { if o[k] == 0 { owns p[k..k + 1]; } } }
verifying "element.c";
extern void need(void* b) { views (b as (uint8*))[0..8]; ensures 0 == 0; }
int32 f(struct s* p, int32* o, int32 n, int32 i) { requires 0 <= i and i < n; requires n <= 1000; owns ar(p, o, n); requires o[i] == 0; ensures result == 0; } by { unfold(ar(p, o, n)); unfold(ar(p, o, n)[i]); step(); have o[i] == 0 by close(); fold(ar(p, o, n)[i]); fold(ar(p, o, n)); step_until(function.exit); close(); }
```

```expect
fail: resource clause 1 of 1 holds its range as initialized
```
