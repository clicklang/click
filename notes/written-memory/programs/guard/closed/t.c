void hide(int *p) { }
int get(int *p) { int r = 0; if (!p) return 0; r = *p; return r; }
int f(void) { int x; int a; int b; hide(&x); a = get(&x); b = get(&x); return a == b; }
int main(void) { return f(); }
