int g = 1;
void seti(int n) { g = n; }
int geti(void) { return g; }
int f(void) { int g = 7; seti(3); g = 4; return geti(); }
