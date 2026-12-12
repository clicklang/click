# A call stating a place's exit value leaves that value there

`take` leaves null in `*o`, `ensures *o == 0`. After the call `o` holds
null, so the branch `o != 0` is decided, and `t`, the old pointer, is freed.

```c filename=take_guard.c
int32* take(int32** o) { int32* t = *o; *o = 0; return t; }
int32* make(void);
void release(int32* p);
int32 f(int32 x) {
    int32* o = make();
    int32* t = take(&o);
    if (o != 0) return 0;
    release(t);
    return x;
}
```

```click
verifying "take_guard.c";
int32* take(int32** o) { owns *o; ensures result == old(*o); ensures *o == 0; }
extern int32* make() { allocates(result, 4); produces *result; ensures result != 0; }
extern void release(int32* p) { consumes allocation(p, 4); consumes *p; }
int32 f(int32 x) { ensures result == x; }
```

```expect
pass
```
