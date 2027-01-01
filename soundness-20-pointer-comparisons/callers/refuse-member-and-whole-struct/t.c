struct s { char c[4]; char d[4]; int k; };
int eq(char *p, char *q) { return p == q; }
int f(struct s *s) { return eq(s->c, (char *)(void *)s); }
