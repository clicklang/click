struct tn { struct tn *l; struct tn *r; };
void drop(struct tn *p);
int f(struct tn *p, struct tn *q) { drop(p); return q == 0; }