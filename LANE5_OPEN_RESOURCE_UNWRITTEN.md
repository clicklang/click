`p` is owned through a resource that `with` holds open. A call that takes `z` is
accepted although nobody has written the bytes since `wipe`. `z` is `p`, stated
only through two stored pointers. Verifies on master 7cd2653e01 and on lane 5's
8fafa18727. The same program is refused when `f` owns `p[0..4]` directly, when it
uses `unfold` and `fold` in place of `with`, and when it calls `look(p)`.

Cause: `with` keeps `buf(p)` listed beside its opened body. The lent range is
traced to `buf(p)`, which then counts as another owner than `p[0..4]`
(`supplier_is_apart`, `src/kernel/primitives/resource_algebra.rs`). Same root as
ledger row 360. The byte is undefined; no wrong value has been shown.

# A byte left unwritten inside an open resource is lent under another name

`z` is `p`, stated only through two stored pointers. Inside the scope `wipe`
leaves `p[0..4]` unwritten, and `look` then reads it.

```c filename=t.c
void wipe(unsigned char *q) { }
int look(const unsigned char *q) { return q[0]; }
void fill(unsigned char *q) { q[0] = 1; q[1] = 1; q[2] = 1; q[3] = 1; }
int f(unsigned char *p, unsigned char **pp, unsigned char **qq, unsigned char *z) {
    wipe(p);
    int r = look(z);
    fill(p);
    return r;
}
```

```click
resource buf(p: uint8*) { owns p[0..4]; }

verifying "t.c";

void wipe(uint8* q) { consumes q[0..4]; produces uninitialized(q[0..4]); }
int32 look(const uint8* q) { views q[0..4]; ensures result == q[0]; }
void fill(uint8* q) { consumes uninitialized(q[0..4]); produces q[0..4]; }
int32 f(uint8* p, uint8** pp, uint8** qq, uint8* z) {
    views pp[0..1];
    requires qq == pp;
    requires pp[0] == p;
    requires z == qq[0];
    owns buf(p);
    ensures result == result;
} by {
    with(buf(p)) { step(); step(); step(); step(); }
    step_until(function.exit);
    close();
}
```

```expect
fail: has not initialized every byte
```
