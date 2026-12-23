struct P { unsigned char a; int b; };
int caller(struct P* p, struct P* q) { q->b = 4; *p = *q; return p->b; }
