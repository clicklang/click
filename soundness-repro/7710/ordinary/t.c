struct buf { int *d; int n; };
void op(int *p);
int a1(struct buf *b, int *out, int n) { int *d = b->d; while (n > 0) { *out = n; n = n - 1; } return d == b->d; }
int a2(struct buf *b, int n) { int *d = b->d; int s = 0; while (n > 0) { s = n; n = n - 1; } return d == b->d; }
int a3(struct buf *b, int *out, int n) { int *d = b->d; while (n > 0) { op(out); n = n - 1; } return d == b->d; }
int a4(struct buf *b, int *out, int n) { while (n > 0) { *out = n; n = n - 1; } return b->d[0]; }
int a5(struct buf *b, int *out, int n) { int *d = b->d; while (n > 0) { *out = n; n = n - 1; } return d[0]; }
int a6(struct buf *b, int *out, int n) { while (n > 0) { *out = n; n = n - 1; } b->d[0] = 1; return b->d[0]; }
int a7(struct buf *b, int *out, int n) { int v = b->d[0]; while (n > 0) { *out = n; n = n - 1; } return v == b->d[0]; }
int a8(struct buf *b, int *out, int n) { int c = b->n; while (n > 0) { *out = n; n = n - 1; } return c == b->n; }
