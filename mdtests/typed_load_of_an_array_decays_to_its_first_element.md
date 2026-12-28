# `load<T[N]>(p)` names an array and decays to its first element

Like an array member, `load<int32[4]>(p)` reads no element: it is the address
of the first one, so it can be indexed, stepped and used as a range's base.
The pointer can also be one recorded at entry.

```c filename=array.c
struct item { int tag; int x[4]; };

int second(struct item *a, int i) {
    int found = a[1].x[i];
    a = 0;
    return found;
}
```

```click
verifying "array.c";

int32 second(struct item* a, int32 i) {
  requires 0 <= i;
  requires i < 4;
  owns a[0..2];
  ensures result == load<int32[4]>(byte_offset(a, 24))[i];
  ensures result == load<int32[4]>(byte_offset(old(a), 24))[i];
  ensures defined(load<int32[4]>(byte_offset(a, 24)) + 4);
  ensures load<int32[4]>(byte_offset(old(a), 24)) == load<int32[4]>(byte_offset(a, 24));
}
```

```expect
pass
```
