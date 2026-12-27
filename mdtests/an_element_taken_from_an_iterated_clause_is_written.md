# An element taken out of a plain iterated clause is written

`mk` fills two unwritten locals and says so with a plain `owns p[k..k + 1]`. Taking one
element out and putting it back changes no byte, so both folds succeed.

```c filename=element.c
void mk(int *p, int *o, int n, int i);
void un(int *p, int *o, int n);
int f(int i) { int p[4]; int o[4]; mk(p, o, 4, i); un(p, o, 4); return 0; }
```

```click
resource ar(p: int32*, o: int32*, n: int32) { owns o[0..n]; forall (k: int32) where 0 <= k and k < n { if o[k] == 0 { owns p[k..k + 1]; } } }
verifying "element.c";
extern void mk(int32* p, int32* o, int32 n, int32 i) { requires n == 4; requires 0 <= i and i < n; consumes uninitialized(p[0..4]); consumes uninitialized(o[0..4]); produces ar(p, o, n); ensures o[i] == 0; }
extern void un(int32* p, int32* o, int32 n) { requires n == 4; consumes ar(p, o, n); produces uninitialized(o[0..4]); produces uninitialized(p[0..4]); ensures 0 == 0; }
int32 f(int32 i) { requires 0 <= i and i < 4; ensures result == 0; } by { step(); step(); step(); unfold(ar(p, o, 4)); unfold(ar(p, o, 4)[i]); fold(ar(p, o, 4)[i]); fold(ar(p, o, 4)); step(); step_until(function.exit); close(); }
```

```expect
pass
```
