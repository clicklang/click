void hide(int *p, int n) { }
int get(int *p, int n) { return *p; }
int f(void) { int x; int a; int b; hide(&x, 1); a = get(&x, 1); b = get(&x, 1); return a == b; }
int main(void) { return f(); }
