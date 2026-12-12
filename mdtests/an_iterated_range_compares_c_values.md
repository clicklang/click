# An iterated range compares C values

An iterated clause's index range and guard compare C values of one type.
A bound with no C value, such as `to_integer(capacity)`, makes the
comparison an Integer one. The refusal used to name `to_integer(k)`, which
the clause never wrote, as "not a C expression".

```c filename=cells.c
void poke(int *data, int *occupied, int capacity) { }
```

```click
resource cells(data: int32*, occupied: int32*, capacity: int32) {
    owns occupied[0..capacity];
    forall (k: int32) where 0 <= k and k < to_integer(capacity) {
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
fail: is not a comparison of C values; an iterated clause's range and guard compare C values of one type
```
