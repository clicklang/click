int g(unsigned *q, unsigned long a) { return (unsigned *)a == q; }
int f(unsigned *q) { return g(q, (unsigned long)q); }
