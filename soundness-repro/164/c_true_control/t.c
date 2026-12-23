struct U { int a; int b; };
struct S { struct U t; int z; };
int h(struct S *s) { s->z = 1; return 0; }
