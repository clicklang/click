void hr(int *p);
void mm(int *p) { hr(p); }
int f(void) { int a = 1; mm(&a); return a - a; }
