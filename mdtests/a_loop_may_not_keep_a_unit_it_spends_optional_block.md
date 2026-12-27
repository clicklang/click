# A loop may not keep a unit it spends

Two equal units of a resource that may hide a heap block are held at the loop head, and each pass
spends one. The unit left does not stand for both.

```c filename=a_loop_may_not_keep_a_unit_it_spends_optional_block.c
void get(int k);
void eat(int k);
int f(int n, int k) {
    get(k);
    get(k);
    while (n > 0) {
        eat(k);
        n = n - 1;
    }
    return 0;
}
```

```click
verifying "a_loop_may_not_keep_a_unit_it_spends_optional_block.c";
resource blk(q: int32*) { owns allocation(q, 4); owns q[0..1]; }
resource r(k: int32) { if k > 0 { let q: int32* where 0 == 0; owns blk(q); } }
extern void get(int32 k) { produces r(k); }
extern void eat(int32 k) { consumes r(k); }
int32 f(int32 n, int32 k) {
    requires n >= 0;
    produces r(k);
    produces r(k);
} by {
    step_until(loop(0).entry);
    loop { invariant n >= 0; decreases n; }
    step();
    close();
}
```

```expect
fail: loop state join changes resource ownership
```
