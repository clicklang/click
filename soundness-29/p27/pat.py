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

SM='void same(int *a, int *b);\n'; SK='extern void same(int32* a, int32* b) { ensures a == b; }\n'
GG='int *get(void);\n'; GK='extern int32* get() { ensures result != 0; produces result[0..1]; produces allocation(result, 4); }\n'
B4='consumes b[0..1]; consumes allocation(b, 4); '
def H(n,c,k): P(n,c,k,'int main(void) { return 0; }')
def R(n,b,top=ID,ktop=IK,sig='int *p',ks='int32* p',res=A,en='0 == 0'): H(n,top+f'int h({sig}) {{ {b} }}\n',ktop+f'int32 h({ks}) {{ {res}ensures {en}; }}\n')
Z='if (r == 0) { return 1; } return 0;'
# undefined: r is freed
R('U_join','int *r = p; if (c) { r = id(p); } else { r = id(p); } free(p); '+Z,sig='int *p, int c',ks='int32* p, int32 c'); R('U_join2','int *r = id(p); if (c) { c = 0; } free(p); '+Z,sig='int *p, int c',ks='int32* p, int32 c'); R('U_join3','int *r = id(p); if (c) { free(p); } else { free(p); } '+Z,sig='int *p, int c',ks='int32* p, int32 c')
R('U_loop','int *r = id(p); free(p); int i = 0; while (i < 2) { i = i + 1; } '+Z); C[-1]=(C[-1][0],C[-1][1],C[-1][2].rstrip('\n')+' by { step_until(loop(0).entry); loop { invariant 0 <= i and i <= 2; decreases 2 - i; } step_until(function.exit); close(); }\n',C[-1][3])
R('U_late',"free(p); same(p, r); "+Z,top=SM,ktop=SK,sig='int *p, int *r',ks='int32* p, int32* r'); R('U_chain','int *s = id(p); int *t = id(s); int *r = id(t); free(p); '+Z); R('U_r','int *r = id(p); free(r); if (p == 0) { return 1; } return 0;')
R('U_two','int *r = id(p); int *s = id(b); free(p); free(b); '+Z,sig='int *p, int *b',ks='int32* p, int32* b',res=A+B4); R('U_two2','int *r = id(b); int *s = id(p); free(p); free(b); '+Z,sig='int *p, int *b',ks='int32* p, int32* b',res=A+B4)
R('U_mal2','int *p = malloc(4); if (p == 0) { return 0; } int *b = malloc(4); if (b == 0) { free(p); return 0; } int *r = id(b); free(b); free(p); '+Z,sig='void',ks='',res='')
P8='consumes p[0..4]; consumes allocation(p, 16); '
R('U_off','int *r = id(p + 1); free(p); '+Z,res=P8); R('U_off2','int *r = id(p); free(p); int *e = r + 1; return 0;',res=P8); R('U_off3','free(p); '+Z,res='requires r == p + 1; '+P8,sig='int *p, int *r',ks='int32* p, int32* r'); R('U_moff','int *p = malloc(16); if (p == 0) { return 0; } int *r = id(p + 2); free(p); '+Z,sig='void',ks='',res='')
R('U_offi','int *r = id(p + i); free(p); '+Z,res='requires 0 <= i and i < 4; '+P8,sig='int *p, int i',ks='int32* p, int32 i'); R('U_sym','int *r = id(p + 1); free(p); '+Z,res='requires 2 <= n and n <= 9; consumes p[0..n]; consumes allocation(p, n * 4); ',sig='int *p, int n',ks='int32* p, int32 n')
R('U_end','int *r = id(p + 4); free(p); '+Z,res=P8)
BX='struct bx { int *p; };\n'
R('U_fldget','int *r = b->p; free(p); '+Z,top=BX,ktop='',sig='struct bx *b, int *p',ks='struct bx* b, int32* p',res='views b->p; requires b->p == p; '+A); R('U_fldf','free(b->p); '+Z,top=BX,ktop='',sig='struct bx *b, int *r',ks='struct bx* b, int32* r',res='views b->p; requires b->p == r; consumes r[0..1]; consumes allocation(r, 4); ')
R('U_real','int *r = id(p); int *q = realloc(p, 8); if (r == q) { return 1; } if (q == 0) { free(p); return 0; } free(q); return 0;',res='consumes uninitialized(p[0..1]); consumes allocation(p, 4); '); R('U_real2','int *r = id(p); int *q = realloc(p, 8); if (q == 0) { free(p); return 0; } if (r == q) { free(q); return 1; } free(q); return 0;',res='consumes uninitialized(p[0..1]); consumes allocation(p, 4); ')
# correct
R('T_arm','int *r = id(b); if (c) { free(p); } else { free(p); } if (r == b) { return 1; } return 0;',sig='int *p, int *b, int c',ks='int32* p, int32* b, int32 c',res=A+'views b[0..1]; '); R('T_arm2','int *r = id(p); if (c) { int *t = id(p); if (t == r) { c = 0; } } if (r == p) { free(p); return 1; } free(p); return 0;',sig='int *p, int c',ks='int32* p, int32 c')
R('T_armeq','int x = 0; if (c) { if (p == b) { x = 1; } } free(p); if (b == 0) { return 1; } return 0;',sig='int *p, int *b, int c',ks='int32* p, int32* b, int32 c',res=A+'views b[0..1]; ')
R('T_ngh','int *a = get(); int *b = get(); int c = 0; if (a + 1 == b) { c = 1; } free(a); if (b == 0) { c = 2; } free(b); return c;',top=GG,ktop=GK,sig='void',ks='',res=''); R('T_ngh2','int *a = get(); int *b = get(); int c = 0; if (b + 1 == a) { c = 1; } free(a); if (b == 0) { c = 2; } free(b); return c;',top=GG,ktop=GK,sig='void',ks='',res=''); R('T_ngh3','free(p); if (b == 0) { return 1; } int *e = b + 1; return 0;',sig='int *p, int *b',ks='int32* p, int32* b',res='requires b == p + 1; '+A+'views b[0..1]; ')
R('T_nghn','int *e = id(p + n); free(p); if (b == 0) { return 1; } return 0;',sig='int *p, int *b, int n',ks='int32* p, int32* b, int32 n',res='requires 1 <= n and n <= 9; requires b == p + n; consumes p[0..n]; consumes allocation(p, n * 4); views b[0..1]; ')
R('T_reuse','int *q = re(p); if (q == 0) { return 0; } int v = *q; free(q); return 1;',top='int *re(int *p) { return p; }\n',ktop='int32* re(int32* p) { consumes p[0..1]; consumes allocation(p, 4); produces result[0..1]; produces allocation(result, 4); ensures result == p; }\n'); R('T_reusex','int *q = re(p); if (q == 0) { return 0; } int v = *q; free(q); return 1;',top='int *re(int *p);\n',ktop='extern int32* re(int32* p) { consumes p[0..1]; consumes allocation(p, 4); produces result[0..1]; produces allocation(result, 4); ensures result == p; }\n')
R('T_lp','int i = 0; while (i < 3) { int *q = malloc(4); if (q != 0) { int *r = id(q); if (r == q) { *q = 1; } free(q); } i = i + 1; } return 0;',sig='void',ks='',res=''); C[-1]=(C[-1][0],C[-1][1],C[-1][2].rstrip('\n')+' by { step_until(loop(0).entry); loop { invariant 0 <= i and i <= 3; decreases 3 - i; } step_until(function.exit); close(); }\n',C[-1][3])
R('T_copy','int *r = id(p); free(p); int *t = r; r = 0; t = 0; return 0;'); R('T_ens','int *r = id(p); int v = (r == p); free(p); return v;',en='result == 1'); R('T_first','int v = *p; int *r = id(p); int w = *r; free(r); return w - v;',en='result == 0')

V2='views b->p; requires b->p == p; '+A
R('F_pre','int *z = b->p; free(p); int *r = b->p; '+Z,top=BX,ktop='',sig='struct bx *b, int *p',ks='struct bx* b, int32* p',res=V2)
R('F_eq','int *r = b->p; free(p); int *s = b->p; if (r == s) { return 1; } return 0;',top=BX,ktop='',sig='struct bx *b, int *p',ks='struct bx* b, int32* p',res='views b->p; '+A,en='result == 1')
R('F_old','free(p); return 0;',top=BX,ktop='',sig='struct bx *b, int *p',ks='struct bx* b, int32* p',res='views b->p; requires b->p == p; '+A,en='b->p == p')
R('F_old2','free(p); return 0;',top=BX,ktop='',sig='struct bx *b, int *p',ks='struct bx* b, int32* p',res='views b->p; '+A,en='b->p == old(b->p)')
R('F_old3','free(p); int *s = b->p; if (s == q) { return 1; } return 0;',top=BX,ktop='',sig='struct bx *b, int *p, int *q',ks='struct bx* b, int32* p, int32* q',res='views b->p; requires b->p == q; '+A,en='result == 1')
R('F_own','free(p); int *s = b->p; '+Z,top=BX,ktop='',sig='struct bx *b, int *p',ks='struct bx* b, int32* p',res='owns b->p; requires b->p == p; '+A)

ML='int *p = malloc(4); if (p == 0) { return 0; } *p = 1; int *r = id(p); int *q = realloc(p, 8); '
R('U_re1',ML+'if (q == 0) { free(p); return 0; } int x = 0; if (r == 0) { x = 1; } free(q); return x;',sig='void',ks='',res='')
R('U_re2',ML+'if (q == 0) { free(p); return 0; } int x = 0; if (r == q) { x = 1; } free(q); return x;',sig='void',ks='',res='')
R('U_re3',ML+'int x = 0; if (r == p) { x = 1; } if (q == 0) { free(p); return 0; } free(q); return x;',sig='void',ks='',res='')
R('T_re1',ML+'if (q == 0) { int x = 2; if (r == p) { x = 0; } free(p); return x; } int y = *q; free(q); return y - 1;',sig='void',ks='',res='',en='result == 0')
R('T_re2',ML+'if (q == 0) { free(p); return 0; } int *s = id(q); int x = 1; if (s == q) { x = 0; } free(q); return x;',sig='void',ks='',res='',en='result == 0')
R('T_re3',ML+'if (q == 0) { free(p); return 0; } p = q; int *s = id(p); int x = 1; if (s == q) { x = *s; } free(p); return x - 1;',sig='void',ks='',res='',en='result == 0')
RP='unsigned long u = (unsigned long)p; int *r = id(p); free(p); int *q = malloc(4); if (q == 0) { return 0; } *q = 1; '
R('T_ru1',RP+'int x = 0; if ((unsigned long)q == u) { int *s = id(q); if (s == q) { x = *s - 1; } } free(q); return x;',en='result == 0')
R('T_ru2',RP+'int x = 0; if ((unsigned long)q == u) { if (q == 0) { x = 5; } int *e = q + 1; } free(q); return x;',en='result == 0')
R('U_ru3',RP+'int x = 0; if ((unsigned long)q == u) { if (r == 0) { x = 5; } } free(q); return x;')
R('U_ru4',RP+'int x = 0; if ((unsigned long)q == u) { if (r == q) { x = 5; } } free(q); return x;')
R('T_ru5',RP+'free(q); int *w = malloc(4); if (w == 0) { return 0; } int *s = id(w); int x = 1; if (s == w) { x = 0; } free(s); return x;',en='result == 0')
JR='resource maybe(p: int32*, error: int32) { if error == 0 { owns allocation(p, 4); owns p[0..1]; } }\n'
def J(n,arm1,arm2,tail,ens='',sig='int *p, int *r, int error',ks='int32* p, int32* r, int32 error',res='requires r == p; ',s1=2,s2=1,end='step_until(function.exit); close();'):
    H(n,f'int h({sig}) {{ int c; if (error != 0) {{ {arm1} }} else {{ {arm2} }} {tail} }}\n',JR+f'int32 h({ks}) {{ {res}consumes p[0..1]; consumes allocation(p, 4); produces maybe(p, error); }} by {{ step(); branch ensuring {{ owns maybe(p, error); {ens}}} {{ true => {{ {"step(); "*s1}fold(maybe(p, error)); }} false => {{ {"step(); "*s2}fold(maybe(p, error)); }} }} {end} }}\n')
J('J_plain','free(p); c = 1;','c = 0;','return c;')
E2='if error == 0 { step_until(function.exit); close(); } else { step_until(function.exit); close(); }'
J('U_jr','free(p); c = 1;','c = 0;','int e = (r == 0); return c;'); J('U_jp','free(p); c = 1;','c = 0;','int e = (p == 0); return c;')
J('U_jarm','free(p); int e = (r == 0); c = 1;','c = 0;','return c;',s1=4)
J('T_jarm2','free(p); c = 1;','int e = (r == 0); c = 0;','return c;',s2=3)
J('T_jarm4','free(p); c = 1;','int e = (p == 0); c = 0;','return c;',s2=3)
J('T_jlive','free(p); c = 1;','c = 0;','int e = (r == 0); return c;',res='')
J('T_jarm3','free(p); int e = (r == 0); c = 1;','c = 0;','return c;',res='',s1=4)
J('J_keepp','free(p); c = 1;','c = 0;','if (error == 0) { int e = (p == 0); } return c;',end=E2); J('J_keepr','free(p); c = 1;','c = 0;','if (error == 0) { int e = (r == 0); } return c;',end=E2)
J('U_goner','free(p); c = 1;','c = 0;','if (error != 0) { int e = (r == 0); } return c;',end=E2)

BB2='struct bx { int *p; };\n'; BS='struct bx *b, int *p, int *a'; BK='struct bx* b, int32* p, int32* a'; A2=A+'consumes a[0..1]; consumes allocation(a, 4); '
def X(n,b,res,en='0 == 0',sig=BS,ks=BK,top='',ktop=''): R(n,b,top=BB2+top,ktop=ktop,sig=sig,ks=ks,res=res,en=en)
VB='views b->p; '; OB='owns b->p; '
X('U_x2free','free(p); free(a); int *r = b->p; '+Z,VB+'requires b->p == p; '+A2); X('U_x2free2','free(a); free(p); int *r = b->p; '+Z,VB+'requires b->p == p; '+A2)
X('U_xlate','free(p); int *r = b->p; same(p, r); '+Z,VB+A2.replace(A2,A),top=SM,ktop=SK); X('U_xstore','free(a); b->p = p; free(p); int *r = b->p; '+Z,OB+A2,'0 == 0')
X('T_xstore2','free(a); b->p = p; int *r = b->p; int x = (r == p); free(p); return x;',OB+A2,'result == 1')
X('T_xbetween','int *r = b->p; free(p); b->p = 0; free(a); int *t = b->p; if (t == 0) { return 1; } return 0;',OB+A2,'result == 1')
X('F_xbetween','int *q = b->q; free(p); b->q = 0; free(a); int *t = b->q; if (t == q) { return 1; } return 0;'.replace('b->q','b->p'),OB+A2,'result == 1')
X('T_xval','int *r = b->p; free(p); int *t = b->p; if (r == t) { return 1; } return 0;',VB+'requires b->p == c; '+A,'result == 1',sig='struct bx *b, int *p, int *c',ks='struct bx* b, int32* p, int32* c')
X('T_xint','int x = *b; free(p); return *b - x;','views b[0..1]; '+A,'result == 0',sig='int *b, int *p',ks='int32* b, int32* p'); X('T_xint2','int x = *b; free(p); free(a); return *b - x;','views b[0..1]; '+A2,'result == 0',sig='int *b, int *p, int *a',ks='int32* b, int32* p, int32* a')
X('F_xint3','int x = *b; free(p); *b = 7; free(a); return *b - x;','owns b[0..1]; requires 0 <= *b; '+A2,'result == 0',sig='int *b, int *p, int *a',ks='int32* b, int32* p, int32* a')
X('T_xint4','free(p); *b = 7; free(a); return *b;','owns b[0..1]; '+A2,'result == 7',sig='int *b, int *p, int *a',ks='int32* b, int32* p, int32* a')
X('F_xre','int x = *p; free(p); int *q = get(); int y = *q; free(q); if (x == y) { return 1; } return 0;',A,'result == 1',sig='int *p',ks='int32* p',top=GG,ktop=GK)
X('F_xdead','free(p); return 0;','requires *p == 5; '+A,'*p == 5',sig='int *p',ks='int32* p')
FN2='void rel(int *p) { free(p); }\n'; FK2='void rel(int32* p) { consumes p[0..1]; consumes allocation(p, 4); }\n'
X('T_xcall','int x = *b; rel(p); return *b - x;','views b[0..1]; '+A,'result == 0',sig='int *b, int *p',ks='int32* b, int32* p',top=FN2,ktop=FK2); X('U_xcall','rel(p); int *r = b->p; '+Z,VB+'requires b->p == p; '+A,top=FN2,ktop=FK2)
FN3='void sr(struct bx *b, int *p) { b->p = p; free(p); }\n'; FK3='void sr(struct bx* b, int32* p) { owns b->p; consumes p[0..1]; consumes allocation(p, 4); ensures b->p == p; }\n'
X('U_xsr','sr(b, p); int *r = b->p; '+Z,OB+A,top=FN3,ktop=FK3); X('F_xsr','int *o = b->p; sr(b, p); int *t = b->p; if (t == o) { return 1; } return 0;',OB+A,'result == 1',top='void sr(struct bx *b, int *p) { b->p = 0; free(p); }\n',ktop=FK3.replace(' ensures b->p == p;',''))
X('U_xarm','if (c) { free(p); int *r = b->p; '+Z+' } free(p); return 0;',VB+'requires b->p == p; '+A,sig='struct bx *b, int *p, int c',ks='struct bx* b, int32* p, int32 c'); X('U_xjoin','if (c) { c = 1; } else { c = 2; } free(p); int *r = b->p; '+Z,VB+'requires b->p == p; '+A,sig='struct bx *b, int *p, int c',ks='struct bx* b, int32* p, int32 c')
X('U_xid','struct bx *c = idb(b); free(p); int *r = c->p; '+Z,VB+'requires b->p == p; '+A,top='struct bx *idb(struct bx *b) { return b; }\n',ktop='struct bx* idb(struct bx* b) { ensures result == b; }\n')
X('U_xloop','free(p); int i = 0; while (i < 2) { i = i + 1; } int *r = b->p; '+Z,VB+'requires b->p == p; '+A); C[-1]=(C[-1][0],C[-1][1],C[-1][2].rstrip('\n')+' by { step_until(loop(0).entry); loop { invariant 0 <= i and i <= 2; decreases 2 - i; } step_until(function.exit); close(); }\n',C[-1][3])
UN='union u { int *p; unsigned long w; };\n'
X('T_xun','unsigned long x = b->w; free(p); return b->w == x;','views b->w; '+A,'result == 1',sig='union u *b, int *p',ks='union u* b, int32* p',top=UN)
X('T_xb','unsigned char x = b[0]; free(p); return b[0] - x;','views b[0..8]; '+A,'result == 0',sig='unsigned char *b, int *p',ks='uint8* b, int32* p')
A3='int *a, int *p','int32* a, int32* p'
def Y(n,b,res,en='result == 5',sig=A3[0],ks=A3[1]): X(n,b,res,en,sig,ks)
MQ='int *q = malloc(4); if (q == 0) { return 5; } *q = 7; int r = 5; '
Y('F_y1','free(p); '+MQ+'if (a == q) { r = *a; } free(q); return r;','requires *a == 5; '+A)
Y('F_y2','free(p); '+MQ+'if (a == q) { r = *a; } free(q); return r;','requires *p == 5; requires a == p; '+A)
Y('F_y3','int u = (a == p); free(p); '+MQ+'if (a == q) { r = *a; } free(q); if (u == 0) { return 5; } return r;','requires *p == 5; '+A)
Y('F_y4','unsigned long n = (unsigned long)p; free(p); '+MQ+'if ((unsigned long)q == n) { r = *q; } free(q); return r;','requires *p == 5; '+A)
Y('F_y5','int v = *p; free(p); '+MQ+'r = *q; free(q); return r;','requires *p == 5; '+A)
Y('T_y6','free(p); '+MQ+'r = *a; free(q); return r;','views a[0..1]; requires *a == 5; '+A)

UU='union u { int *p; unsigned long w; };\n'; US='union u *b, int *p, int *a'; UKK='union u* b, int32* p, int32* a'
def V(n,b,res,en='0 == 0',sig=US,ks=UKK,top=UU): R(n,b,top=top,ktop='',sig=sig,ks=ks,res=res,en=en)
V('F_z1','unsigned long x = b->w; free(p); b->w = 3; free(a); return b->w == x;','owns b->w; '+A2,'result == 1')
V('T_z1','free(p); b->w = 3; free(a); return b->w == 3;','owns b->w; '+A2,'result == 1')
V('U_z2','b->p = p; free(p); if (b->p == 0) { return 1; } return 0;','owns b->p; '+A)
V('U_z3','free(p); if (b->p == 0) { return 1; } return 0;','views b->p; requires b->p == p; '+A)
V('F_z4','unsigned long x = b->w; free(p); b->p = a; return b->w == x;','owns *b; '+A,'result == 1')
BY=('unsigned char *b, int *p, int *a','uint8* b, int32* p, int32* a')
V('F_z5','unsigned char x = b[1]; free(p); b[1] = 7; free(a); return b[1] == x;','owns b[0..8]; '+A2,'result == 1',*BY,top='')
V('T_z5','unsigned char x = b[1]; free(p); b[2] = 7; free(a); return b[1] == x;','owns b[0..8]; '+A2,'result == 1',*BY,top='')
V('F_z6','unsigned char x = b[i]; free(p); b[j] = 7; free(a); return b[i] == x;','owns b[0..8]; requires 0 <= i and i < 8; requires 0 <= j and j < 8; '+A2,'result == 1','unsigned char *b, int *p, int *a, int i, int j','uint8* b, int32* p, int32* a, int32 i, int32 j',top='')
V('F_z7','unsigned char x = b[1]; free(p); *(int *)(void *)b = 7; free(a); return b[1] == x;','owns b[0..8]; requires aligned(b, 4); '+A2,'result == 1',*BY,top='')
V('T_z7','unsigned char x = b[5]; free(p); *(int *)(void *)b = 7; free(a); return b[5] == x;','owns b[0..8]; requires aligned(b, 4); '+A2,'result == 1',*BY,top='')
V('F_z8','unsigned char x = b[1]; free(p); un(b); free(a); return b[1] == x;','owns b[0..8]; '+A2,'result == 1',*BY,top='void un(unsigned char *b) { b[1] = 3; }\n'); C[-1]=(C[-1][0],C[-1][1],C[-1][2].replace('int32 h(','void un(uint8* b) { owns b[0..8]; }\nint32 h(',1),C[-1][3])
V('F_z9','int x = *p; free(p); int *q = malloc(4); if (q == 0) { return 1; } *q = 9; int y = *q; free(q); return x == y;',A,'result == 1','int *p','int32* p',top='')
V('F_z10','int x = c[0]; free(p); *d = 7; free(a); return c[0] == x;','owns d[0..1]; requires c == d; '+A2,'result == 1','int *c, int *d, int *p, int *a','int32* c, int32* d, int32* p, int32* a',top='')
if __name__=='__main__': exec(open('w.py').read().split("if __name__=='__main__':")[1].replace('\n    ','\n'))
