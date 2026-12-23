struct s { char a; int b; };
int f(void) { struct s d; d.a = 1; d.b = 2; unsigned char *q = (unsigned char *)(void *)&d; int r = q[1]; int k = 0;
  if (r < 128) { k = k + 1; } if (r >= 128) { k = k + 1; } return k; }
