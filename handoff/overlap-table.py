out=[]
def T(n,w,c,k): out.append(f'=== {n} {w}\n{c.strip()}\n---\n{k.strip()}\n')
H='''#include <stdlib.h>
struct s { int x; int z[4]; int w; }; struct l { int n; int *p; };
struct s g; int ga[4]; int G;
'''
def P(n,h,hk,f,fk,true,false,pre=''):
    # f body text; true/false claims
    T('T_'+n,'true',H+h+f, hk+fk.replace('@',true)); 
    for i,x in enumerate(false if isinstance(false,list) else [false]): T(f'F{i}_'+n,'false',H+h+f, hk+fk.replace('@',x))
def BAD(n,h,hk,f,fk): T('B_'+n,'false',H+h+f,hk+fk)
f0='int32 f() { ensures @; }'
B0='int32 f() { ensures result == result; }'
# whole struct + member
h='int h(struct s *n, int *q) { n->z[1] = 7; return q[0]; }\n'; k='int32 h(struct s* n, int32* q) { owns *n; views q[0..1]; ensures n->z[1] == 7; ensures result == old(q[0]); }\n'
ini='struct s a = {1,{2,3,4,5},6}; int b[2] = {8,9}; '
P('whole',h,k,'int f(void) { '+ini+'int r = h(&a, b); return r; }\n',f0,'result == 8','result != 8')
BAD('whole',h,k,'int f(void) { '+ini+'int r = h(&a, a.z + 1); return r; }\n',B0)
BAD('whole_w',h,k,'int f(void) { '+ini+'int r = h(&a, &a.w); return r; }\n',B0)
BAD('whole_ptr',h,k,'int f(void) { '+ini+'int *u = &a.x; int r = h(&a, u); return r; }\n',B0)
BAD('whole_cast',h,k,'int f(void) { '+ini+'struct s *c = &a; int r = h(c, a.z + 3); return r; }\n',B0)
# bytes over int
h='int h(unsigned char *n, int *q) { n[0] = 7; return q[0]; }\n'; k='int32 h(uint8* n, int32* q) { owns n[0..4]; views q[0..1]; ensures result == old(q[0]); }\n'
P('byte',h,k,'int f(void) { '+ini+'int r = h((unsigned char *)(void *)&a.z[1], &a.z[2]); return r; }\n',f0,'result == 4','result != 4')
BAD('byte',h,k,'int f(void) { '+ini+'int r = h((unsigned char *)(void *)&a.z[1], &a.z[1]); return r; }\n',B0)
BAD('byte_mid',h,k,'int f(void) { '+ini+'int r = h((unsigned char *)(void *)&a.z[0] + 1, &a.z[1]); return r; }\n',B0)
BAD('byte_mid2',h,k,'int f(void) { '+ini+'int r = h((unsigned char *)(void *)&a.z[0] + 2, a.z); return r; }\n',B0)
P('byte_after',h,k,'int f(void) { '+ini+'int r = h((unsigned char *)(void *)&a.z[1], &a.z[2]); return a.z[1]; }\n',f0,'result == 7','result == 3')
# global direct
h='int h(int *p) { p[0] = 5; return g.x; }\n'; k='int32 h(int32* p) { owns p[0..1]; views g.x; ensures p[0] == 5; ensures result == old(g.x); }\n'
P('glob',h,k,'int f(void) { g.x = 1; g.w = 2; int r = h(&g.w); return r; }\n','int32 f() { owns g; ensures @; }','result == 1','result != 1')
BAD('glob',h,k,'int f(void) { g.x = 1; int r = h(&g.x); return r; }\n','int32 f() { owns g; }')
BAD('glob_p',h,k,'int f(int *p) { int r = h(p); return r; }\n','int32 f(int32* p) { owns p[0..1]; owns g; requires p == &g.x; }')
P('glob_p',h,k,'int f(int *p) { int r = h(p); return r; }\n','int32 f(int32* p) { owns p[0..1]; owns g; requires g.x == 3; ensures @; }','result == 3','result != 3')
# callee without mention of the global
h='int h(int *p) { p[0] = 5; return G; }\n'
0 and BAD('unm',h,'int32 h(int32* p) { owns p[0..1]; ensures p[0] == 5; }\n','int f(void) { G = 1; int r = h(&G); return r; }\n','int32 f() { owns G; }')
# stable across a call: callee writes via p a global the caller reads directly
h='void h(int *p) { p[0] = 5; }\n'; k='void h(int32* p) { owns p[0..1]; ensures p[0] == 5; }\n'
P('direct',h,k,'int f(void) { G = 1; h(&G); return G; }\n','int32 f() { owns G; ensures @; }','result == 5',['result == 1'])
P('direct_eq',h,k,'int f(int *p) { G = 1; h(p); return G; }\n','int32 f(int32* p) { owns G; requires p == &G; ensures @; }','result == 5',['result == 1','result != 5'])
P('direct_eq2',h,k,'int f(int **p) { G = 1; h(*p); return G; }\n','int32 f(int32** p) { owns G; views p[0..1]; requires *p == &G; ensures @; }','result == 5',['result == 1','result != 5'])
P('views_eq',h,k,'int f(int *p, int *q) { h(p); return q[0]; }\n','int32 f(int32* p, int32* q) { owns p[0..2]; requires q == p; ensures @; }','result == 5',['result != 5','result == old(q[0])'])
# owned range whose length/pointer lives in memory
h='void h(struct l *n) { n->n = 1; }\n'
P('len',h,'void h(struct l* n) { owns n->n; owns n->p[0..2]; views n->p; ensures n->n == 1; }\n','int f(void) { int b[2] = {3,4}; struct l a; a.n = 2; a.p = b; h(&a); return a.n; }\n',f0,'result == 1',['result != 1','result == 2'])
h='void h(struct l *n, int *q) { n->p = q; n->p[0] = 9; }\n'; k='void h(struct l* n, int32* q) { owns n->p; owns n->p[0..1]; owns q[0..1]; ensures n->p == q; ensures q[0] == 9; }\n'
P('swap',h,k,'int f(void) { int b[2] = {3,4}; struct l a; a.p = b; h(&a, b + 1); return b[0]; }\n',f0,'result == 3 or result == result','result == 9')
P('swap2',h,k,'int f(void) { int b[2] = {3,4}; struct l a; a.p = b; h(&a, b + 1); return *a.p; }\n',f0,'result == 9','result == 3')
BAD('swap_same',h,k,'int f(void) { int b[2] = {3,4}; struct l a; a.p = b; h(&a, b); return *a.p; }\n',B0)
h='void h(struct l *n) { n->n = 4; }\n'
BAD('len_grow',h,'void h(struct l* n) { requires n->n == 2; owns n->n; views n->p; owns n->p[0..n->n]; ensures n->n == 4; }\n','int f(void) { int b[4] = {1,2,3,4}; int c = 6; struct l a; a.n = 2; a.p = b; h(&a); b[3] = 1; return b[9]; }\n',B0)
# empty ranges and variable lengths, same pointer
h='int h(int *p, int n, int *q, int m) { if (n > 0) p[0] = 5; return m > 0 ? q[0] : 0; }\n'; k='int32 h(int32* p, int32 n, int32* q, int32 m) { requires 0 <= n; requires 0 <= m; owns p[0..n]; views q[0..m]; }\n'
P('len0',h,k,'int f(int *p) { p[0] = 1; int r = h(p, 0, p, 1); return p[0]; }\n','int32 f(int32* p) { owns p[0..1]; ensures @; }','result == 1','result != 1')
BAD('len1',h,k,'int f(int *p) { p[0] = 1; int r = h(p, 1, p, 1); return p[0]; }\n','int32 f(int32* p) { owns p[0..1]; }')
BAD('lenv',h,k,'int f(int *p, int n) { int r = h(p, n, p + 2, 2); return r; }\n','int32 f(int32* p, int32 n) { requires 0 <= n; requires n <= 3; owns p[0..4]; }')
P('lenv',h,k,'int f(int *p, int n) { int r = h(p, n, p + 3, 1); return 1; }\n','int32 f(int32* p, int32 n) { requires 0 <= n; requires n <= 3; owns p[0..4]; ensures @; }','result == 1','result != 1')
# pointer returned into the same object
h='int *h(int *p, int i) { p[0] = 2; return p + i; }\n'; k='int32* h(int32* p, int32 i) { requires 0 <= i; requires i <= 2; owns p[0..3]; ensures p[0] == 2; ensures result == p + i; ensures p[1] == old(p[1]); }\n'
P('ret',h,k,'int f(int i) { int b[3] = {5,6,7}; int *q = h(b, i); *q = 8; return b[1]; }\n','int32 f(int32 i) { requires 0 <= i; requires i <= 2; requires i == 1; ensures @; }','result == 8',['result == 6','result != 8'])
P('ret0',h,k,'int f(int i) { int b[3] = {5,6,7}; int *q = h(b, i); *q = 8; return b[0]; }\n','int32 f(int32 i) { requires 0 <= i; requires i <= 2; requires i == 0; ensures @; }','result == 8',['result == 2','result != 8'])
h='int *h(int *p, int *q, int c) { return c ? p : q; }\n'; k='int32* h(int32* p, int32* q, int32 c) { ensures result == p or result == q; }\n'
P('pick',h,k,'int f(int c) { int b[3] = {5,6,7}; int *q = h(b, b + 2, c); if (q == b) { return 1; } return 0; }\n','int32 f(int32 c) { ensures @; }','result == 0 or result == 1',['result == 0','result == 1'])
# same pointer twice, views only
h='int h(int *p, int *q) { return p[0] == q[0]; }\n'; k='int32 h(int32* p, int32* q) { views p[0..1]; views q[0..1]; ensures result == 1 implies p[0] == q[0]; ensures p[0] == q[0] implies result == 1; }\n'
P('vv',h,k,'int f(void) { int b = 4; return h(&b, &b); }\n',f0,'result == 1','result != 1')
# struct copy between members / same object
h='void h(struct s *p, struct s *q) { *p = *q; p->x = 9; }\n'; k='void h(struct s* p, struct s* q) { owns *p; views *q; ensures p->x == 9; ensures p->w == old(q->w); }\n'
P('copy',h,k,'int f(void) { '+ini+'struct s c = a; c.w = 77; h(&a, &c); return a.w; }\n',f0,'result == 77','result == 6')
BAD('copy',h,k,'int f(void) { '+ini+'h(&a, &a); return a.w; }\n',B0)
# recursion
h='void h(int *p, int n) { if (n > 0) { p[0] = n; h(p + 1, n - 1); } }\n'; k='void h(int32* p, int32 n) { requires 0 <= n; decreases n; owns p[0..n]; ensures 0 < n implies p[0] == n; }\n'
P('rec',h,k,'int f(void) { int b[3] = {5,6,7}; h(b, 2); return b[2]; }\n',f0,'result == 7','result != 7')
P('rec2',h,k,'int f(void) { int b[3] = {5,6,7}; h(b, 2); h(b + 1, 2); return b[1]; }\n',f0,'result == 2','result == 1')
BAD('rec_over','void h(int *p, int n) { if (n > 0) { p[0] = n; h(p, n - 1); } }\n',k,'int f(void) { return 0; }\n',B0)
# named resource + raw
R='resource cell(p: int32*) { owns p[0..1]; }\n'
h='int h(int *p) { return G; }\n'; k=R+'int32 h(int32* p) { owns cell(p); views G; ensures result == old(G); }\n'
BAD('res_g',h,k,'int f(void) { G = 1; int r = h(&G); return r; }\n','int32 f() { owns G; } by { step(); fold(cell(&G)); step(); }')
h='int h(int *p, int *q) { return 0; }\n'; k=R+'int32 h(int32* p, int32* q) { owns cell(p); owns cell(q); ensures result == 0; ensures p != q; }\n'
BAD('res_same',h,k,'int f(int *p) { return h(p, p); }\n','int32 f(int32* p) { owns cell(p); }')
BAD('res_half',h,k,'int f(int *p, int *q) { return h(p, q); }\n','int32 f(int32* p, int32* q) { owns cell(p); requires q == p; }')

h='void h(int *p, int *q) { p[0] = 5; q[0] = 6; }\n'; k='void h(int32* p, int32* q) { owns p[0..1]; owns q[0..1]; ensures p[0] == 5; ensures q[0] == 6; }\n'
for n,pre,ok in [('lt','i < j',1),('ne','i != j',1),('le','i <= j',0),('gap','i + 1 <= j',1),('none','0 <= i',0),('sum','i + j == 3',1),('sum2','i + j == 2',0)]:
    F='int f(int *t, int i, int j) { h(t + i, t + j); return t[i]; }\n'
    FK='int32 f(int32* t, int32 i, int32 j) { requires 0 <= i; requires i <= 3; requires 0 <= j; requires j <= 3; requires %s; owns t[0..4]; ensures @; }'%pre
    if ok: P('sy_'+n,h,k,F,FK,'result == 5','result != 5')
    else: BAD('sy_'+n,h,k,F,FK.replace('ensures @;','ensures result == 5;')); BAD('sz_'+n,h,k,F,FK.replace('ensures @;',''))
# modular arithmetic on unsigned indices
for n,a1,a2,ok in [('u1','t + i','t + (i + 1)',1),('u2','t + (i & 1)','t + (i & 3)',0),('u3','t + (i & 1)','t + 2 + (i & 1)',1),('u4','t + (i % 2)','t + ((i + 2) % 2)',0),('u5','t + (i % 2)','t + ((i + 1) % 2)',1),('u6','t + (unsigned char)(i + 254)','t + (unsigned char)(i + 255)',None)]:
    F=f'int f(int *t, unsigned i) {{ h({a1}, {a2}); return 1; }}\n'; FK='int32 f(int32* t, uint32 i) { requires i <= 2; owns t[0..256]; ensures @; }'
    if ok: P('un_'+n,h,k,F,FK,'result == 1','result != 1')
    elif ok==0: BAD('un_'+n,h,k,F,FK.replace('ensures @;',''))
# struct arrays & nested
F='int f(void) { struct s v[2] = {{1,{2,3,4,5},6},{11,{12,13,14,15},16}}; h(&v[1].x, &v[%s].w); return v[1].x; }\n'
P('sa',h,k,F%0,f0,'result == 5',['result == 11','result == 6'])
F='int f(void) { struct s v[2] = {{1,{2,3,4,5},6},{11,{12,13,14,15},16}}; h((int *)(void *)&v[1], &v[1].x); return v[1].x; }\n'
BAD('sa_x',h,k,F,B0)
BAD('sa_end',h,k,'int f(void) { struct s v[2] = {{1,{2,3,4,5},6},{11,{12,13,14,15},16}}; h(&v[0].w + 1, &v[0].x); return v[1].x; }\n',B0)
BAD('mem_end',h,k,'int f(void) { '+ini+'h(a.z + 4, &a.x); return a.w; }\n',B0)
BAD('mem_end2',h,k,'int f(void) { '+ini+'h(a.z + 4, &a.w); return a.w; }\n',B0)
# union
U='union u { int i; unsigned char b[4]; };\n'
hb='int h(int *p, unsigned char *q) { p[0] = 5; return q[0]; }\n'; kb='int32 h(int32* p, uint8* q) { owns p[0..1]; views q[0..1]; ensures result == old(q[0]); ensures p[0] == 5; }\n'
BAD('uni',U+hb,kb,'int f(void) { union u a; a.i = 1; return h(&a.i, a.b + 1); }\n',B0)
P('uni',U+hb,kb,'int f(void) { union u a; a.i = 1; unsigned char c[2] = {3,4}; int r = h(&a.i, c + 1); return r; }\n',f0,'result == 4','result != 4')
open('a260.txt','w').write('\n'.join(out)); print(len(out))
