# A body opened beside unwritten memory states its facts there

`unfold` records that `s->data[k]` is written and names its value. The fact `defined(*p)`
speaks of the memory with both.

```c filename=a_body_opened_beside_unwritten_memory_states_its_facts_there.c
struct a { int *data; int cap; };
void od(struct a *s);
void g(struct a *s, int k, int *u) { od(s); s->data[k] = 3; }
```

```click
verifying "a_body_opened_beside_unwritten_memory_states_its_facts_there.c";
resource cell(p: int32*) { field value: int32; owns *p; fact defined(*p); fact *p == value; }
resource st(s: struct a*) { field cap: int32; owns *s; fact s->cap == cap; }
extern void od(struct a* s) { owns o: st(s); ensures s->data == old(s->data); ensures s->cap == old(s->cap); }
void g(struct a* s, int32 k, int32* u) {
    requires 0 <= k and k < 4;
    owns *s;
    consumes c: cell(s->data + k);
    owns uninitialized(u[0..1]);
    ensures 0 == 0;
} by {
    let o = fold(st(s), { cap: s->cap });
    step();
    let { cap: d } = unfold(o);
    let { value: v } = unfold(c);
    step();
    step_until(function.exit);
    close();
}
```

```expect
pass
```
