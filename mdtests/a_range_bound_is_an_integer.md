# A range bound is an integer

A range counts elements, so its bounds are integers. A pointer bound in a
resource body used to be accepted there and stop where the resource was
used, as "internal error: segment end did not evaluate to an integer
index"; it is now a type error where the body is declared.

```c filename=cells.c
void poke(int *data, int *occupied, int capacity) { }
```

```click
resource cells(data: int32*, capacity: int32) {
    owns data[0..data];
}

verifying "cells.c";

void poke(int32* data, int32* occupied, int32 capacity) {
    owns cells(data, capacity);
    ensures true;
}
```

```expect
fail: the range end `data` has type `int32*`; a range bound counts elements and must be an integer, in composite resource `cells` body
```
