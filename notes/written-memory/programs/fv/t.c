int get(int *p) { return *p; }
int f(void) { int x; int a; int b; a = get(&x); b = get(&x); return a == b; }
int g(void) { int x; int a; a = get(&x); if (a < 5) { return 1; } if (a >= 5) { return 1; } return 0; }
int main(void) { return f(); }
