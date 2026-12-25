import w; from w import *
w.C.clear(); P=w.P
N='struct nd { struct nd *next; int v; };\n'
# correct C
P('T_int1','int h(int *p) { unsigned long u = (unsigned long)p; free(p); int *q = malloc(4); if (q == 0) { return 2; } if ((unsigned long)q == u) { *q = 7; } else { *q = 7; } int x = *q; free(q); return x; }\n',f'int32 h(int32* p) {{ {A}ensures result == 7 or result == 2; }}\n',M)
P('T_int2','int h(int *p) { unsigned long u = (unsigned long)p; free(p); int *q = malloc(4); if (q == 0) { return 2; } if ((unsigned long)q == u) { if (q == 0) { free(q); return 3; } } free(q); return 7; }\n',f'int32 h(int32* p) {{ {A}ensures 0 == 0; }}\n',M)
P('T_adj1','int h(int *p, int *q) { int a = 0; if (p + 1 == q) { a = 1; } free(p); if (q == 0) { return 1; } return 0; }\n',f'int32 h(int32* p, int32* q) {{ {A}views q[0..1]; ensures 0 == 0; }}\n',M.replace('h(a)','h(a, a+1)'))
P('T_adj2','int h(int *p, int *q) { int a = 0; if (q + 1 == p) { a = 1; } free(p); if (q == 0) { return 1; } int *e = q + 1; return 0; }\n',f'int32 h(int32* p, int32* q) {{ {A}views q[0..1]; ensures 0 == 0; }}\n',M.replace('h(a)','h(a, malloc(4))'))
P('T_adj3','int h(void) { int y = 1; int *r = &y; { int z = 5; if (&z + 1 == r) { z = 6; } } if (r == 0) { return 1; } return 0; }\n','int32 h() { ensures 0 == 0; }\n',M0)
P('T_adj4','int h(void) { int y = 1; int *r = &y; { int z = 5; if (r + 1 == &z) { z = 6; } } if (r == 0) { return 1; } return 0; }\n','int32 h() { ensures 0 == 0; }\n',M0)
P('T_next',N+'int h(struct nd *n) { struct nd *t = n->next; free(n); if (t == 0) { return 1; } return 0; }\n','int32 h(struct nd* n) { consumes *n; consumes allocation(n, 16); ensures 0 == 0; }\n','int main(void) { struct nd *n = malloc(16); n->next = 0; printf("%d", h(n)); }')
P('T_rm',N+'int h(struct nd **o) { struct nd *n = *o; *o = n->next; free(n); if (*o == 0) { return 1; } return 0; }\n','int32 h(struct nd** o) { owns *o; consumes **o; consumes allocation(*o, 16); ensures 0 == 0; }\n'.replace('**o; c','(*o)[0..1]; c'),'int main(void) { struct nd *n = malloc(16); n->next = 0; printf("%d", h(&n)); }')
P('T_clr','struct bx { int *p; };\nint h(struct bx *b) { free(b->p); b->p = 0; if (b->p == 0) { return 1; } return 0; }\n','int32 h(struct bx* b) { owns b->p; consumes b->p[0..1]; consumes allocation(b->p, 4); ensures result == 1; }\n','int main(void) { struct bx b; b.p = malloc(4); printf("%d", h(&b)); }')
P('T_nul',ID+'int h(int *p) { int *r = id(p); free(p); r = 0; if (r == 0) { return 1; } return 0; }\n',IK+f'int32 h(int32* p) {{ {A}ensures result == 1; }}\n',M)
P('T_new',ID+'int h(int *p) { int *r = id(p); free(r); r = malloc(4); if (r == 0) { return 1; } int *s = id(r); if (s == r) { free(s); return 1; } return 0; }\n',IK+f'int32 h(int32* p) {{ {A}ensures result == 1; }}\n',M)
P('T_two',ID+'int h(int *p, int *q) { int *r = id(q); free(p); if (r == q) { return 1; } return 0; }\n',IK+f'int32 h(int32* p, int32* q) {{ {A}views q[0..1]; ensures result == 1; }}\n',M.replace('h(a)','h(a, malloc(4))'))
P('T_may',ID+'int h(int *p, int c) { int *r = id(p); if (c) { free(p); return 1; } if (r == 0) { return 2; } free(p); return 1; }\n',IK+f'int32 h(int32* p, int32 c) {{ {A}ensures 0 == 0; }}\n',M.replace('h(a)','h(a, 0)'))
P('T_blk',ID+'int h(void) { int y = 1; int *r = id(&y); { int z = 5; int *s = id(&z); if (s == r) { return 2; } } if (r == 0) { return 1; } return 0; }\n',IK+'int32 h() { ensures 0 == 0; }\n',M0)
P('T_re','int h(int *p) { int *q = realloc(p, 8); if (q == 0) { free(p); return 1; } if (q == 0) { return 3; } free(q); return 1; }\n',f'int32 h(int32* p) {{ {A}ensures 0 == 0; }}\n',M)
# undefined C, cleanup style
P('U_cp','int h(int *p) { int *q = p; free(p); if (q == p) { return 1; } return 0; }\n',f'int32 h(int32* p) {{ {A}ensures 0 == 0; }}\n',M); P('U_eqp','int h(int *p, int *q) { free(p); if (q == p) { return 1; } return 0; }\n',f'int32 h(int32* p, int32* q) {{ {A}ensures 0 == 0; }}\n',M.replace('h(a)','h(a, a)')); P('U_fld','struct bx { int *p; };\nint h(struct bx *b, int *p) { free(p); if (b->p == 0) { return 1; } return 0; }\n',f'int32 h(struct bx* b, int32* p) {{ views b->p; requires b->p == p; {A}ensures 0 == 0; }}\n','int main(void) { struct bx b; b.p = malloc(4); printf("%d", h(&b, b.p)); }')
if __name__=='__main__': exec(open('w.py').read().split("if __name__=='__main__':")[1].replace('\n    ','\n'))
