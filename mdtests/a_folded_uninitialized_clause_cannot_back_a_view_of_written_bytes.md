# A folded `uninitialized` clause cannot back a view of written bytes

`make` returns `raw(b)`, which claims nothing about `b->d[0]`. `read` views the
same storage through `plain(b)`, whose clause says the bytes are written.

```c filename=a_folded_uninitialized_clause_cannot_back_a_view_of_written_bytes.c
struct box { int *d; int n; };
void make(struct box *b);
int read(struct box *b) { return b->d[0]; }
void both(struct box *b) { make(b); read(b); }
```

```click
verifying "a_folded_uninitialized_clause_cannot_back_a_view_of_written_bytes.c";
resource raw(b: struct box*) { owns *b; owns uninitialized(b->d[0..1]); }
resource plain(b: struct box*) { owns *b; owns b->d[0..1]; }
extern void make(struct box* b) { consumes *b; produces raw(b); }
int32 read(struct box* b) { views plain(b); ensures 0 == 0; }
void both(struct box* b) { consumes *b; produces raw(b); } by { step(); step(); step_until(function.exit); close(); }
```

```expect
fail: cannot supply `views plain(b)` at this call
```
