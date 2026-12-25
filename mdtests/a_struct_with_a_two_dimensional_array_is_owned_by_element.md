# A struct with a two-dimensional array is owned by element

Owning the struct, directly or through a named resource, gives each scalar
element of the array its own cell.

```c filename=grid.c
struct Grid { int head; short cells[2][3]; };

int set(struct Grid *g) {
  g->cells[1][2] = 7;
  g->cells[0][2] = 5;
  return g->cells[1][2];
}

int get(struct Grid *g) { return g->cells[1][2]; }
```

```click
verifying "grid.c";

resource Owned(g: struct Grid*) { owns *g; }

int32 set(struct Grid* g) {
  owns *g;
  ensures result == 7;
}

int32 get(struct Grid* g) {
  owns Owned(g);
  ensures 0 == 0;
} by {
  unfold(Owned(g));
  step();
  fold(Owned(g));
  close();
}
```

```expect
pass
```
