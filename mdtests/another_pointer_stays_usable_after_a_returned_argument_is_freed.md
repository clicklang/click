# Another pointer stays usable after a returned argument is freed

`k` is `p`, and nothing places `r` in the block at `p`.

```c filename=t.c
int *same(int *p);
void drop(int *p);
int f(int *p, int *r) {
    int *k = same(p);
    drop(k);
    return r == 0;
}
```
```click
verifying "t.c";

extern int32* same(int32* p) {
    requires p != 0;
    consumes p[0..4];
    consumes allocation(p, 16);
    produces result[0..4];
    produces allocation(result, 16);
    ensures result == p;
}

extern void drop(int32* p) {
    requires p != 0;
    consumes p[0..4];
    consumes allocation(p, 16);
}

int32 f(int32* p, int32* r) {
    requires p != 0;
    consumes p[0..4];
    consumes allocation(p, 16);
    ensures 0 == 0;
}
```
```expect
pass
```
