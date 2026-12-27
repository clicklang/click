void take(int *p); void take2(int *p); void take_cell(int *p); int peek(int *p); int peek_cell(int *p); void touch(int *p); void touch2(int *p); void nop(void);
int f(int *p, int *q, int n) { int i = 0; while (i < 1) { i = i + 1; take(p); touch(p); } return 0; }
