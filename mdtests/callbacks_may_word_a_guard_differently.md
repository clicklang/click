# Callbacks may word a guard differently

`keep` returns the block exactly when `Positive` asks for it, and the cell in
more cases. The `ensures` of `told` makes `result == 1` and `result != 0` the
same condition.

```c filename=keep.c
int32 keep(int32 n, int32 *p);
int32 told(int32 n, int32 *p);
```

```click
verifying "keep.c";

contract int32 Positive(int32 n, int32* p) {
    consumes allocation(p, 4);
    consumes p[0..1];
    if n > 0 { produces allocation(p, 4); }
    if n > 0 and n < 9 { produces p[0..1]; }
}
contract int32 Told(int32 n, int32* p) {
    consumes allocation(p, 4);
    if result != 0 { produces allocation(p, 4); }
}
extern int32 keep(int32 n, int32* p) {
    consumes allocation(p, 4);
    consumes p[0..1];
    if n >= 1 { produces allocation(p, 4); }
    if n >= 1 { produces p[0..1]; }
}
extern int32 told(int32 n, int32* p) {
    consumes allocation(p, 4);
    if result == 1 { produces allocation(p, 4); }
    ensures result == 0 or result == 1;
}
theorem keep_is_positive() {
    ensures Positive(&keep) by { reveal(Positive(&keep)); close(); }
}
theorem told_is_told() {
    ensures Told(&told) by { reveal(Told(&told)); close(); }
}
```

```expect
pass
```
