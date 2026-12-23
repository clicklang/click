verifying "a.c";
void f(struct s* d) { owns d->m; owns d->b; ensures d->b == 4; }
int32 h(struct s* d) { owns d[0..1]; ensures result == 7; }
