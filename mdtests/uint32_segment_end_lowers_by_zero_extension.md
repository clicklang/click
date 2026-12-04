# A `uint32` segment end lowers by zero extension

A range bound of type `uint32` widens to the `uint64` range kind by zero
extension, as an `int32` or `int64` bound widens by sign extension. It used to
stop lowering with the internal error "segment end did not evaluate to an
integer index".

```c filename=store_first.c
void store_first(int **slot, unsigned n, int *v) { if (n > 0) *slot = v; }
```

```click
verifying "store_first.c";

void store_first(int32** slot, uint32 n, int32* v) {
    owns slot[0..n];
    ensures 1 == 1;
}
```

```expect
pass
```
