# A returned path can create and destroy members with the returned authority

A helper can package private memory at the returned pointer. Its inverse
recovers both the memory and the fact certified by the member body.

```c filename=returned_member.c
int32* issue(int32* pool, int32* p) { p[0] = 7; return p; }
void retire(int32* pool, int32* p) {}
```

```click
authorized resource slot(pool: int32*, p: int32*) {
    owns p[0..1];
    fact p[0] == 7;
}
verifying "returned_member.c";
int32* issue(int32* pool, int32* p) {
    owns authority(slot(pool, _));
    consumes p[0..1];
    requires defined(count(slot(pool, _)) + 1);
    produces slot(pool, result);
    ensures result == p;
    ensures count(slot(pool, _)) == old(count(slot(pool, _))) + 1;
} by {
    step_until(function.exit);
    create(slot(pool, result));
}
void retire(int32* pool, int32* p) {
    owns authority(slot(pool, _));
    consumes slot(pool, p);
    produces p[0..1];
    ensures p[0] == 7;
    ensures count(slot(pool, _)) == old(count(slot(pool, _))) - 1;
} by {
    step_until(function.exit);
    destroy(slot(pool, p));
    have p[0] == 7;
}
```

```expect
pass
```
