struct s { int a; int b; };
void *memset(void *p, int c, unsigned long n);
void *memcpy(void *d, const void *s, unsigned long n);
void f(struct s *s) { memset(s, 0, 8); }
