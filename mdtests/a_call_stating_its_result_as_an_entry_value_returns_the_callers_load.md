# A call stating its result as an entry value returns the caller's load

`take` returns what `*o` held at entry, `ensures result == old(*o)`, and
leaves null there. The call's result is the caller's own load of `o`, which
holds `p`, so the branch `t == 0` is decided by what the caller knows of `p`:
`make`'s result is not null. `release(t)` then frees `p`'s allocation.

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
int32 f(int32 x) { ensures result == x; }
```

```expect
pass
```
