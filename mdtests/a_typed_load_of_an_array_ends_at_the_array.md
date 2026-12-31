# A typed load of an array ends at the array

`load<int32[4]>(p)` names the array at `p` as the member `a[1].x` does, so a
sum past the array's end is not defined, even where the struct goes on.

```c filename=array_end.c
struct item { int tag; int x[4]; int after; };

int zero(struct item *a) { return 0; }
```

```click
verifying "array_end.c";

int32 zero(struct item* a) {
  owns a[0..2];
  ensures defined(load<int32[4]>(byte_offset(a, 28)) + 5);
}
```

```expect
fail: `ensures defined((load<int32[4]>(byte_offset(a, 28)) + 5))` failed
```
