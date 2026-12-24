# A function produces no unwritten cell before its pointer

`half` promises both cells before `q` and writes only one, so a caller could
read `q[-2]` with nothing in it.

```c filename=a_function_produces_no_unwritten_cell_before_its_pointer.c
void half(int *q) {
    q[-1] = 1;
}
```

```click
verifying "a_function_produces_no_unwritten_cell_before_its_pointer.c";

void half(int32* q) {
    consumes uninitialized(q[-2..0]);
    produces q[-2..0];
}
```

```expect
fail: as initialized memory, but has not initialized every byte of it
```
