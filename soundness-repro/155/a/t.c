struct s { char a; int b; };
int h(struct s *p) { unsigned char *q = (unsigned char *)(void *)p; int r = q[1]; int k = 0;
  if (r < 128) { k = k + 1; } if (r >= 128) { k = k + 1; } return k; }
int f(void) { struct s d; d.a = 1; d.b = 2; return h(&d); }
