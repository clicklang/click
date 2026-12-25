struct s { char c; int i; };
int h(struct s *p) { unsigned char *q = (unsigned char *)(void *)p; return q[2]; }
