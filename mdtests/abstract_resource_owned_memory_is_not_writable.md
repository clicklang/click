# an abstract resource's own memory is not writable while it is held

`obj` owns the cell its `size` was read from. A function that holds both the
cell and the instance is refused, since a store would leave `size` stale.

```c filename=smash.c
int get(int *p);
int smash(int *p) { p[0] = 1; return get(p); }
```

```click
verifying "smash.c";
abstract resource obj(p: int32*) {
    field size: int32;
    owns p[0..1];
}
extern int32 get(int32* p) {
    owns o: obj(p);
    ensures o.size == old(o.size);
    ensures result == o.size;
}
int32 smash(int32* p) {
    owns p[0..1];
    owns o: obj(p);
    ensures result == old(o.size);
}
```

```expect
fail: overlapping owned memory resource facts
```
