struct s { char c; int i; };
int f(struct s *p, struct s **o, struct s **oo, struct s *z) { return ((unsigned char *)(void *)z)[1]; }
