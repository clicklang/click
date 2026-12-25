struct s { char c; int i; };
int f(struct s *p) { return ((unsigned char *)(void *)p)[1]; }
