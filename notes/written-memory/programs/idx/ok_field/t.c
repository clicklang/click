struct r { unsigned long n; };
void f(unsigned *s, struct r *r) { s[r->n] = 1; }
