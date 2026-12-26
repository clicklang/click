# An element left unwritten does not go back to a plain iterated clause

The call takes `p[i]` under another name and leaves it unwritten, so `p[i]` no longer
fits the plain `owns p[k..k + 1]` it came from.

```c filename=element.c
void un1(int *q);
int f(int *p, int *o, int n, int i, int j, int *q) { un1(q); return 0; }
```

```click
resource ar(p: int32*, o: int32*, n: int32) { owns o[0..n]; forall (k: int32) where 0 <= k and k < n { if o[k] == 0 { owns p[k..k + 1]; } } }
verifying "element.c";
extern void un1(int32* q) { consumes q[0..1]; produces uninitialized(q[0..1]); ensures 0 == 0; }
int32 f(int32* p, int32* o, int32 n, int32 i, int32 j, int32* q) { requires 0 <= i and i < n; requires 0 <= j and j < n; requires n <= 1000; requires i != j; requires q == p + i; owns ar(p, o, n); requires o[i] == 0; requires o[j] == 0; ensures result == 0; } by { unfold(ar(p, o, n)); unfold(ar(p, o, n)[i]); unfold(ar(p, o, n)[j]); step(); have o[i] == 0 by close(); have o[j] == 0 by close(); fold(ar(p, o, n)[i]); fold(ar(p, o, n)[j]); fold(ar(p, o, n)); step_until(function.exit); close(); }
```

```expect
fail: `fold(ar(p, o, n)[i])` refused
```
