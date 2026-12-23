exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7668d'
D='#include <stdlib.h>\nunion w { int i; int *q; };\nstruct u { int tag; union w w; };\nint f(struct u *p, struct u *o, int *r) { *o = *p; return *r; }\n'
K='int32 f(struct u* p, struct u* o, int32* r) { owns p->tag; owns p->w.i; owns o->tag; owns o->w.i; views *r; ensures result == old(*r); }\n'
def t(n,c,k): cfd(O,n,D+c,K+k)
t('F_arr','int t(int *m, struct u *p) { struct u *o = (struct u *)m; return f(p, o, m + 3); }','int32 t(int32* m, struct u* p) { owns m[0..4]; owns p->tag; owns p->w.i; requires m[3] == 7; ensures result == 7; }')
t('F_arr2','int t(int *m, struct u *p) { return f(p, (struct u *)m, m + 3); }','int32 t(int32* m, struct u* p) { owns m[0..4]; owns p->tag; owns p->w.i; requires m[3] == 7; ensures result == 7; }')
t('F_chr','int t(char *m, struct u *p) { struct u *o = (struct u *)m; return f(p, o, (int *)(m + 12)); }','int32 t(int8* m, struct u* p) { owns m[0..16]; owns p->tag; owns p->w.i; ensures 0 == 0; }')
t('F_contract','int t(struct u *p, struct u *o, int *r) { return f(p, o, r); }','int32 t(struct u* p, struct u* o, int32* r) { owns p->tag; owns p->w.i; owns o->tag; owns o->w.i; views *r; requires r == cast(o, int32*) + 3; ensures result == old(*r); }')
t('F_mal','int t(void) { struct u *a = malloc(sizeof(struct u)); if (a == 0) { return 7; } int *m = malloc(16); if (m == 0) { free(a); return 7; } a->tag = 1; m[0] = 0; m[1] = 0; m[2] = 0; m[3] = 7; int k = f(a, (struct u *)m, m + 3); free(a); free(m); return k; }','int32 t() { ensures result == 7; }')
t('T_same','int t(struct u *p, struct u *o, int *z) { return f(p, o, z); }','int32 t(struct u* p, struct u* o, int32* z) { owns p->tag; owns p->w.i; owns o->tag; owns o->w.i; views *z; ensures result == old(*z); }')
# in one function, high half named by int pointer
cfd(O,'F_one',D+'int t(int *m, struct u *p) { struct u *o = (struct u *)m; *o = *p; return m[3]; }','int32 t(int32* m, struct u* p) { owns m[0..4]; owns p->tag; owns p->w.i; requires m[3] == 7; ensures result == 7; }')
cfd(O,'F_two',D+'int t(int *m, struct u *p) { struct u *o = (struct u *)m; *o = *p; return m[3]; }','int32 t(int32* m, struct u* p) { owns m[0..3]; views m[3..4]; owns p->tag; owns p->w.i; ensures result == old(m[3]); }')
cfd(O,'F_uq',D+'int t(union w *u, int *m) { union w *o = (union w *)m; *o = *u; return m[1]; }','int32 t(union w* u, int32* m) { owns m[0..2]; owns u->i; requires m[1] == 7; ensures result == 7; }')
