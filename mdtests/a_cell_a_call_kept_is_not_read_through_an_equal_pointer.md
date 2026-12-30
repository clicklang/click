# A cell a call kept is not read through an equal pointer

`ends` keeps the middle cell of the three it takes. `e[0]` is that cell, and the
pieces on both sides of it do not lend it.

```c filename=t.c
void ends(int *cells);
void set(int *cell);

int f(int *a, int *e) {
    ends(a);
    return e[0] == 3;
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

int32 f(int32* a, int32* e) {
    requires e == a + 1;
    consumes a[0..5];
}
```

```expect
fail: missing resource fact `views e[0]`
```
