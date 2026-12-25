void uc(int *d); int f(int *d) { int i; int s; i = 0; s = 0; while (i < 3) { s = d[0]; uc(d); i = i + 1; } return s; }
