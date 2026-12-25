void lose(unsigned char *a);
void f(unsigned char *a) { lose(a); }
int g(void) { unsigned char a[1]; a[0] = 1; f(a); return a[0]; }
