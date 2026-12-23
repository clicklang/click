struct s {long a[4]; long b;};
void f(struct s *s, int i){ long *q = s->a; q[i] = 2; }
int g(struct s *s) { f(s, 536870912); return 0; }
