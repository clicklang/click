int g(int *p) { int r; int *c = malloc(24); if (c == 0) return 0; r = p == c; free(c); return r; }
