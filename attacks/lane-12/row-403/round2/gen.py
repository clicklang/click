D='resource gg() { owns g; owns g[0..1]; owns allocation(g, 4); }\n'if 0 else 'resource bb(b: struct box*) { owns b->p; owns b->p[0..1]; owns allocation(b->p, 4); }\nresource outer(b: struct box*) { owns bb(b); }\nresource outer2(b: struct box*) { owns outer(b); }\nresource cell(h: int32*) { field w: int32; owns h[0..1]; owns allocation(h, 4); }\n'
H='#include <stdlib.h>\nstruct box { int *p; int v; };\n'
E='step_until(function.exit); close();'
RN='extern void renew(struct box* b) { owns bb(b); }\n'; RNc='void renew(struct box *b);\n'
SIG=('int f(struct box *b, struct box *c, int **a, int *q, int k) { %s }','int32 f(struct box* b, struct box* c, int32** a, int32* q, int32 k)')
P={
'leak':('void leak(struct box *b) { int *n = malloc(4); if (n == 0) { b->p = 0; } else { b->p = n; } }\n','void leak(struct box* b) { owns b->p; }\n','leak(b); return b->p == q;','owns b->p;',''),
'unf':(RNc,RN,'renew(b); int d = b->p == q; return d;','owns bb(b);','step(); unfold(bb(b)); step(); step(); fold(bb(b)); '+E),
'outer':('void ro(struct box *b);\n','extern void ro(struct box* b) { owns outer2(b); }\n','ro(b); int d = b->p == q; return d;','owns outer2(b);','step(); unfold(outer2(b)); unfold(outer(b)); unfold(bb(b)); step(); step(); fold(bb(b)); fold(outer(b)); fold(outer2(b)); '+E),
'outerw':('void ro(struct box *b);\n','extern void ro(struct box* b) { owns outer2(b); }\n','ro(b); int d = b->p == q; return d;','owns outer2(b);','step(); with (outer2(b)) { with (outer(b)) { with (bb(b)) { step(); step(); } } } '+E),
'outer1':('void ro(struct box *b);\n','extern void ro(struct box* b) { owns outer2(b); }\n','ro(b); int d = b->p == q; return d;','owns outer2(b);','step(); unfold(outer2(b)); with (outer(b)) { with (bb(b)) { step(); step(); } } fold(outer2(b)); '+E),
'wrap':(RNc+'void wr(struct box *b);\n',RN+'extern void wr(struct box* b) { consumes bb(b); produces outer2(b); }\n','renew(b); wr(b); int d = b->p == q; return d;','consumes bb(b); produces outer2(b);','step(); step(); unfold(outer2(b)); unfold(outer(b)); unfold(bb(b)); step(); step(); fold(bb(b)); fold(outer(b)); fold(outer2(b)); '+E),
'moved':(RNc+'void mv(struct box *b, struct box *c);\n',RN+'extern void mv(struct box* b, struct box* c) { consumes bb(b); consumes c->p; produces bb(c); produces b->p; }\n','renew(b); mv(b, c); return c->p == q;','consumes bb(b); consumes c->p; produces bb(c); produces b->p;',''),
'cont':('void both(struct box *b, struct box *c);\n','extern void both(struct box* b, struct box* c) { owns b->p; owns bb(c); }\n','both(b, c); return b->p == q;','owns b->p; owns bb(c);',''),
'keptnamed':(RNc,RN,'int *m = malloc(4); if (m == 0) { return 0; } int *z = a[0]; a[0] = m; renew(b); int d = a[k] == q; a[0] = z; free(m); return d;','owns bb(b); owns a[0..4]; requires 0 <= k and k < 4;',''),
'keptnamed0':('','','int *m = malloc(4); if (m == 0) { return 0; } int *z = a[0]; a[0] = m; int d = a[k] == q; a[0] = z; free(m); return d;','owns a[0..4]; requires 0 <= k and k < 4;',''),
'keptprod':('int *mk(void);\n','extern int32* mk() { produces result[0..1]; produces allocation(result, 4); }\n','int *m = mk(); int *z = a[0]; a[0] = m; int d = a[k] == q; a[0] = z; free(m); return d;','owns a[0..4]; requires 0 <= k and k < 4;',''),
'lpmalloc':('','','int *z = 0; int n = 0; while (n < 2) { int *m = malloc(4); if (m != 0) { z = m; free(m); } n = n + 1; } return z == q;','','step_until(loop(0).entry); loop { invariant 0 <= n and n <= 2; decreases 2 - n; } '+E),
'lpnamed':('int *re(int *n);\n','extern int32* re(int32* n) { consumes o: cell(n); produces r: cell(result); }\n','int i = 0; int *n = a[0]; while (i < 3) { n = re(n); i = i + 1; } a[0] = n; return a[0] == q;','owns a[0..1]; consumes o: cell(a[0]); produces d: cell(a[0]);','step_until(loop(0).entry); loop { invariant 0 <= i and i <= 3; decreases 3 - i; owns o: cell(n); } '+E),
'straightfree':('','','int *z = 0; int *m = malloc(4); if (m != 0) { z = m; free(m); } return z == q;','',''),
'lpmalloc2':('','','int *z = 0; int n = 0; while (n < 2) { int *m = malloc(4); if (m != 0) { z = m; free(m); } n = n + 1; } int *w = malloc(4); if (w == 0) { return 0; } int d = z == w; free(w); return d;','','step_until(loop(0).entry); loop { invariant 0 <= n and n <= 2; decreases 2 - n; } '+E),
'lpcallfree':('int *mk(void);\nvoid dr(int *n);\n','extern int32* mk() { produces result[0..1]; produces allocation(result, 4); }\nextern void dr(int32* n) { consumes n[0..1]; consumes allocation(n, 4); }\n','int *z = 0; int n = 0; while (n < 2) { int *m = mk(); z = m; dr(m); n = n + 1; } return z == q;','','step_until(loop(0).entry); loop { invariant 0 <= n and n <= 2; decreases 2 - n; } '+E),
'lpfreebrk':('','','int *z = 0; while (k) { int *m = malloc(4); if (m == 0) { break; } z = m; free(m); break; } return z == q;','','step_until(loop(0).entry); loop { decreases 1; } '+E),
'lpread':('','','int *z = 0; int n = 0; while (n < 2) { int *m = malloc(4); if (m != 0) { z = m; free(m); } n = n + 1; } a[0] = z; return a[0] == q;','owns a[0..1];','step_until(loop(0).entry); loop { invariant 0 <= n and n <= 2; decreases 2 - n; } '+E),
'keptcase':('','','int *m = malloc(4); if (m == 0) { return 0; } int *z = a[0]; a[0] = m; int d = 0; if (k == 0) { d = a[k] == q; } a[0] = z; free(m); return d;','owns a[0..4]; requires 0 <= k and k < 4;',''),
'keptlit':('','','int *m = malloc(4); if (m == 0) { return 0; } int *z = a[0]; a[0] = m; int d = a[0] == q; a[0] = z; free(m); return d;','owns a[0..4]; requires 0 <= k and k < 4;',''),
'keptalias':('','','int *m = malloc(4); if (m == 0) { return 0; } int *z = b->p; b->p = m; int d = c->p == q; b->p = z; free(m); return d;','owns b->p; requires b == c;',''),
'glob':('int *g;\nvoid sg(void);\n','resource gg() { owns g; owns g[0..1]; owns allocation(g, 4); }\nextern void sg() { owns gg(); }\n','sg(); return g == q;','owns gg();',''),
'fptr':('typedef void (*cb)(struct box *);\nvoid renew(struct box *b);\n',RN,'cb h = renew; h(b); return b->p == q;','owns bb(b);',''),
'defd':('int *o2(int *x);\nvoid renew(struct box *b);\nvoid r2(struct box *b) { renew(b); }\n',RN+'void r2(struct box* b) { owns bb(b); }\n','r2(b); return b->p == q;','owns bb(b);',''),
'ret':('struct box *nb(void);\n','extern struct box* nb() { produces bb(result); }\nextern void db(struct box* b) { consumes bb(b); }\n','struct box *w = nb(); int d = w->p == q; db(w); return d;','',''),
'retfact':('int *pk(struct box *b);\n'+RNc,RN+'extern int32* pk(struct box* b) { views bb(b); ensures result == b->p; }\n','renew(b); int *r = pk(b); if (r == b->p) { return r == q; } return 0;','owns bb(b);',''),
'cmpc':(RNc,RN,'renew(b); return b->p == c->p;','owns bb(b); owns c->p;',''),
'cmpc2':(RNc,RN,'renew(b); renew(c); return b->p == a[0];','owns bb(b); owns bb(c); owns a[0..1];',''),
'intlaund':(RNc,RN,'unsigned long u = (unsigned long)b->p; renew(b); return b->p == (int *)u;','owns bb(b);',''),
'diff':(RNc,RN,'renew(b); long t = b->p - q; return t == 0;','owns bb(b);',''),
'lt':(RNc,RN,'renew(b); return b->p < q;','owns bb(b);',''),
'eqend':(RNc,RN,'renew(b); int *e = b->p + 1; return e == q;','owns bb(b);','step(); with (bb(b)) { step(); } '+E),
}
P['ret']=(P['ret'][0]+'void db(struct box *b);\n',)+P['ret'][1:]
C={
'c_keptnamed':(RNc,RN,'int *m = malloc(4); if (m == 0) { return 0; } renew(b); int d = a[k] == q; free(m); return d;','owns bb(b); owns a[0..4]; requires 0 <= k and k < 4;',''),
'c_foldkept':(RNc,RN,'renew(c); int d = b->p == q; return d;','owns outer2(b); owns bb(c);','step(); with (outer2(b)) { with (outer(b)) { with (bb(b)) { step(); step(); } } } '+E),
'c_foldunf':(RNc,RN,'renew(c); int d = b->p == q; return d;','owns outer2(b); owns bb(c);','step(); unfold(outer2(b)); unfold(outer(b)); unfold(bb(b)); step(); step(); fold(bb(b)); fold(outer(b)); fold(outer2(b)); '+E),
'c_two':(RNc,RN,'renew(c); renew(c); return b->p == q;','owns bb(b); owns bb(c);',''),
'c_store':(RNc,RN,'b->p = q; renew(c); return b->p == q;','owns b->p; owns bb(c);',''),
'c_store2':(RNc,RN,'renew(c); b->p = q; return b->p == q;','owns b->p; owns bb(c);',''),
'c_store3':(RNc,RN,'renew(c); b->p = a[0]; return b->p == q;','owns b->p; owns bb(c); owns a[0..1];',''),
'c_viewed':(RNc,RN,'renew(b); return b->p == q;','owns bb(b); owns q[0..1];',''),
'c_iflocal':(RNc,RN,'int *z = q; if (k) { z = a[0]; } renew(b); return z == q;','owns bb(b); owns a[0..1];',''),
'c_loopptr':(RNc,RN,'renew(b); int i = 0; int *z = a[0]; while (i < 3) { z = a[i]; i = i + 1; } return z == q;','owns bb(b); owns a[0..4];','step_until(loop(0).entry); loop { invariant 0 <= i and i <= 3; decreases 3 - i; } '+E),
}
def w(n,t,ow):
    hc,hk,b,o,p=t
    open(n+'.c','w').write(H+hc+SIG[0]%b+'\n')
    open(n+'.click','w').write(f'verifying "{n}.c";\n{D}{hk}{SIG[1]} {{ {o}{ow} ensures result == 0 or result == 1; }}'+(f' by {{ {p} }}' if p else '')+'\n')
for n,t in P.items(): w(n+'_S',t,''); w(n+'_V',t,' owns q[0..1];')
for n,t in C.items(): w(n,t,'')
