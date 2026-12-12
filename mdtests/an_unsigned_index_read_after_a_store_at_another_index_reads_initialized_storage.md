# An unsigned index read after a store at another index reads initialized storage

`values[x]` for an unsigned `x` scales the 64-bit widening of `x`. After the
store `values[y] = 9` the read may or may not be the stored cell, and in the
case that it is not, it reads the initializer's bytes. The read's unsigned
bound `x < 4` places it inside them, as a signed bound does for a signed
index, so there is no uninitialized read to exclude.

```c filename=unsigned_read.c
int read(unsigned int x, unsigned int y) {
    int values[4] = {1, 2, 3, 4};
    values[y] = 9;
    return values[x];
}
```

```click
verifying "unsigned_read.c";
int32 read(uint32 x, uint32 y) {
    requires x < 4u32;
    requires y < 4u32;
    ensures true;
}
```

```expect
pass
```
