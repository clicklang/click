int c;
__attribute__((const)) int f(int x) { c = c + 1; return x; }
int g(void) { c = 0; f(1); f(1); return c; }
