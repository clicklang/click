# `at` before an instance exists names where it is introduced

An instance a call produces did not exist yet at the call's entry, so
`at(call(touch, 0).entry, c.tag)` is refused, and the message names the point
where `c` starts to exist.

```c filename=retired.c
void touch(int *p) {}
void caller(int *p) { touch(p); }
```

```click
verifying "retired.c";
resource box(p: int32*) {
    field tag: int32;
    owns p[0..1];
}
void touch(int32* p) {
    consumes b: box(p);
    produces c: box(p);
    ensures c.tag == 0;
} by {
    unfold(b);
    let c = fold(box(p), { tag: 0 });
}
void caller(int32* p) {
    consumes b: box(p);
    produces c: box(p);
} by {
    let { c: c } = step(touch, { b: b });
    have at(call(touch, 0).entry, c.tag) == 0 by { close(); }
}
```

```expect
fail: `c` did not exist yet at `call(touch, 0).entry`; it was introduced at `statement(0).exit`
```
