struct s { char c; int i; };
int f(struct s **o, int k) { struct s *z = o[k]; return ((unsigned char *)(void *)z)[1]; }
