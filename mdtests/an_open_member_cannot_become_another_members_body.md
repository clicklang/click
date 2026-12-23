# A member whose body is open cannot become the body of another member

`create(outer(pool, p))` consumes `slot(pool, p)` as its private body. The
cell of that slot is still exposed, so whoever receives `outer` could open it
again.

```c filename=an_open_member_cannot_become_another_members_body.c
void f(int* pool, int* p) { p[0] = 7; }
```

```click
authorized resource slot(pool: int32*, p: int32*) { owns p[0..1]; }
authorized resource outer(pool: int32*, p: int32*) { owns slot(pool, p); }
verifying "an_open_member_cannot_become_another_members_body.c";
void f(int32* pool, int32* p) {
    owns authority(outer(pool, _));
    requires count(outer(pool, _)) < 5;
    consumes slot(pool, p);
    produces outer(pool, p);
    ensures count(outer(pool, _)) == old(count(outer(pool, _))) + 1;
} by { unfold(slot(pool, p)); step(); create(outer(pool, p)); step_until(function.exit); close(); }
```

```expect
fail: population body is open
```
