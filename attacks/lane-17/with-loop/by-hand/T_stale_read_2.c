void take(int *p); void give(int *p); void take_two(int *p); void take_cell(int *p); void set2(int *p); int peek(int *p); void use_two(int *p);
struct s { int *d; int n; };
int f(struct s *s, int *p, int *q, int n) { int v = s->n; while (n) { s->n = 0; break; } return s->n; }
