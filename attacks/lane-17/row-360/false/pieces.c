void hide(int *p) { }
void back(int *p) { p[0] = 2; }
int f(int *s) { hide(s); back(s); int a = s[0]; s[0] = 1; return a; }
int run(void) { int x[2]; x[0] = 1; x[1] = 1; int a = f(x); return a; }
