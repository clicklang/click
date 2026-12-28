# a pointer stays usable while a call may keep its block in a named resource

`park` returns another block, and gives back `held(k, p)`, which may hold the
block at `p`. `unpark` hands it back.

```c filename=t.c
int *park(int *p, int k);
void unpark(int *p, int k);
void relk(int *p);
int f(int *p, int *q) {
    int *n = park(p, 1);
    unpark(p, 1);
    int u = q == 0;
    relk(n);
    relk(p);
    return u;
}
```

```click
resource blk(p: int32*) { owns p[0..4]; owns allocation(p, 16); fact p != 0; }
abstract resource held(k: int32, p: int32*);
verifying "t.c";
extern int32* park(int32* p, int32 k) { consumes blk(p); produces blk(result); produces held(k, p); ensures result != p; }
extern void unpark(int32* p, int32 k) { consumes held(k, p); produces blk(p); }
extern void relk(int32* p) { consumes blk(p); }
int32 f(int32* p, int32* q) { consumes blk(p); requires q == p; ensures 0 == 0; }
```

```expect
pass
```
