verifying "a.c";
int g(struct u *p, struct u *o) { owns p->tag; owns p->w.i; owns o->tag; owns o->w.i; ensures result == old(o->w.i); }
int f(struct u *a, struct u *b) { owns a->tag; owns a->w.i; owns b->tag; owns b->w.i; requires a->w.i == 1; requires b->w.i == 2; ensures result == 2; }
