# A view of a pair is lent from separate pieces

Each caller supplies every piece of the resource it lends: two cells of one
array, two locals, two bytes of one literal, or a cell and an empty range
at its address, which needs no bytes. Two separate `views` clauses may name one object twice.

```c filename=a_view_of_a_pair_is_lent_from_separate_pieces.c
void two(int *s, int *r) { }
void ends(int *s, int *r, int n, int m) { }
void bytes(const unsigned char *s, const unsigned char *r) { }
void each(int *s, int *r) { }
int cells(int *d) { two(d, d + 1); return 1; }
int locals(void) { int x[2]; int y; x[0] = 1; x[1] = 2; y = 3; two(&x[0], &x[1]); two(&x[1], &y); return y; }
int literal(void) { const unsigned char *p = (const unsigned char *)"ab"; bytes(p, p + 1); return 1; }
int empty(int *d) { ends(d, d, 1, 0); return 1; }
int twice(int *d) { each(d, d); return 1; }
```

```click
verifying "a_view_of_a_pair_is_lent_from_separate_pieces.c";

resource pair(p: int32*, q: int32*) { owns *p; owns *q; }

resource byte_pair(p: const uint8*, q: const uint8*) { owns p[0..1]; owns q[0..1]; }

resource spans(p: int32*, q: int32*, n: int32, m: int32) { owns p[0..n]; owns q[0..m]; }

void two(int32* s, int32* r) { views pair(s, r); }
void ends(int32* s, int32* r, int32 n, int32 m) {
    requires 0 <= n;
    requires 0 <= m;
    views spans(s, r, n, m);
}
void bytes(const uint8* s, const uint8* r) { views byte_pair(s, r); }
void each(int32* s, int32* r) { views *s; views *r; }

int32 cells(int32* d) { owns d[0..2]; ensures result == 1; }
int32 locals() { ensures result == 3; }
int32 literal() { ensures result == 1; }
int32 empty(int32* d) { owns *d; ensures result == 1; }
int32 twice(int32* d) { owns *d; ensures result == 1; }
```

```expect
pass
```
