extern const int v;
void s(void);
int f(void) { int a = v; s(); return a == v; }
