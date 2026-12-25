# an abstract resource owns the memory its fields describe

`obj` owns the cell its `size` was read from. The memory goes in with `pack`,
stays with the instance across `get`, and comes back out with `unpack`.

```c filename=owned.c
void pack(int *p);
int get(int *p);
void unpack(int *p);
int round_trip(int *p) {
    p[0] = 7;
    pack(p);
    int size = get(p);
    unpack(p);
    p[0] = 1;
    return size;
}
```

```click
verifying "owned.c";
abstract resource obj(p: int32*) {
    field size: int32;
    owns p[0..1];
}
extern void pack(int32* p) {
    consumes p[0..1];
    produces o: obj(p);
    ensures o.size == old(p[0]);
}
extern int32 get(int32* p) {
    owns o: obj(p);
    ensures o.size == old(o.size);
    ensures result == o.size;
}
extern void unpack(int32* p) {
    consumes o: obj(p);
    produces p[0..1];
    ensures p[0] == old(o.size);
}
int32 round_trip(int32* p) {
    owns p[0..1];
    ensures result == 7;
    ensures p[0] == 1;
}
```

```expect
pass
```
