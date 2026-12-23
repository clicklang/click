verifying "z.c";
resource bx(p: struct P *) { owns *p; }
extern struct P *mp() { produces bx(result); ensures aligned(result, 4); ensures result->u == 5; ensures result->v == 2; }
extern int *mk() { allocates(result, 4); produces *result; }
extern void fi(int *a) { consumes allocation(a, 4); consumes *a; }
extern void fp(struct P *p) { consumes *p; }
void cp(int *a, int *b) { owns *a; owns *b; ensures *a == old(*b); }
int t() { ensures result == 5; }
