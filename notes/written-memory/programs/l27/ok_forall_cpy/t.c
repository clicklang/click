struct s { int a; int b; };
void *memset(void *p, int c, unsigned long n);
void *memcpy(void *d, const void *s, unsigned long n);
void f(int *p, int *s) { memcpy(p, s, 8); }
