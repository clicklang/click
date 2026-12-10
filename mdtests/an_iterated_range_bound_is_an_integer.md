# An iterated range bound is an integer

The index of an iterated clause ranges over integers, so a pointer bound
is a type error. It used to be refused as a guard that reads cells the
body does not own.

```c filename=cells.c
void poke(int *data, int *occupied, int capacity) { }
```

```click
resource cells(data: int32*, occupied: int32*, capacity: int32) {
    owns occupied[0..capacity];
    forall (k: int32) where 0 <= k and k < data {
        if occupied[k] == 0 {
            owns data[k..k + 1];
        }
    }
}

verifying "cells.c";

void poke(int32* data, int32* occupied, int32 capacity) {
    owns cells(data, occupied, capacity);
    ensures true;
}
```

```expect
fail: the index range bound `data` has type `int32*`; `k` ranges over integers
```
