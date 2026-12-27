int rd(int *p) { return *p; }
void set(int *p) { *p = 2; }
int f(int *s) { int a; a = rd(s); set(s); a = *s; *s = 1; return a; }
