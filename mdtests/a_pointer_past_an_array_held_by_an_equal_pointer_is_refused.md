# A pointer past an array held by an equal pointer is refused

After the call a cell is held under the name `d` and the rest under `a`. `d + 6`
is past the end of both, so forming it is undefined.

```c filename=t.c
void ends(int *cells);
void set(int *cell);

int *f(int *a, int *d) {
    set(d + 4);
    return d + 6;
}
```

```click
verifying "t.c";

extern void ends(int32* cells) {
    consumes cells[0..3];
    produces cells[0..1];
    produces cells[2..3];
}

extern void set(int32* cell) {
    owns cell[0..1];
}

int32* f(int32* a, int32* d) {
    requires d == a;
    owns a[0..5];
}
```

```expect
fail: pointer arithmetic left the pointed-to object
```
