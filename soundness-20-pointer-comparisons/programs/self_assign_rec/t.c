struct r { int a; int b; };
void f(struct r *d, struct r *s) { if (d != s) { d->a = s->a; d->b = s->b; } }
