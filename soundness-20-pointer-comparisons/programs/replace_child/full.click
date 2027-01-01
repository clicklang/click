verifying "t.c";
void f(struct t* p, struct t* o, struct t* n) { owns *p; views o[0..1]; views (p->l)[0..1]; }
