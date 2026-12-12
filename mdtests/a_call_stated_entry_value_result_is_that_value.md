# A call's stated entry-value result is the value, not any value

`take` returns what `*o` held at entry, `ensures result == old(*o)`, and
leaves null there. The call's result is the caller's own load of `o`, which
holds `p`, and `*t` is `x`: a claim that the function returns `x + 1` is refused.

```c filename=take_value.c
int32* take(int32** o) { int32* t = *o; *o = 0; return t; }
int32* make(void);
void release(int32* p);
int32 f(int32 x) {
    int32* p = make();
    *p = x;
    int32* o = p;
    int32* t = take(&o);
    if (t == 0) return 0;
    int32 v = *t;
    release(t);
    return v;
}
```

```click
verifying "take_value.c";
int32* take(int32** o) { owns *o; ensures result == old(*o); ensures *o == 0; }
extern int32* make() { allocates(result, 4); produces *result; ensures result != 0; }
extern void release(int32* p) { consumes allocation(p, 4); consumes uninitialized(*p); }
int32 f(int32 x) { requires x < 100; ensures result == x + 1; }
```

```expect
fail: failed for `5:38 (in f)`
```
