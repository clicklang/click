void w(int *p) { p[0] = 1; }
void caller(int *p) { p[0] = 7; w(p); }
