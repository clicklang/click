int g(void);
int f(void) { return g(); }
__asm__(".set g, k2");
