void hide(int *p) { }
void two(int *p) { *p = 2; }
void back(int *p) { *p = 1; }
int f(int *s) { int a; hide(s); two(s); a = *s; back(s); return a; }
