exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
D='''struct box { int *p; int v; }; struct two { struct box a; struct box b; }; union u { int *p; long l; }; struct ub { union u w; int v; }; struct bb { struct box *in; int v; }; struct ar { int *p[2]; int v; };
int *G; struct box *GB;
struct box *make(int *p); struct ub *mku(int *p); struct bb *mkb(int *p); struct ar *mka(int *p, int *q); struct two *mkt(int *p, int *q); int **mkpp(int *p);
void set(int *a, int v); void keep(struct box *d, int *p); void inb(struct box *d, int v); void vv(struct box *d, int v); void stg(int *p); void wrg(int v); int *ld(struct box *d); void thr(int **a, int v); void setl(int *a, int n, int v); void both(struct box *d, int *q, int v); void opq(struct box *d);
'''
SP={'make':'struct box* make(int32* p) { produces *result; ensures aligned(result, 8); ensures result->p == p; }',
'mku':'struct ub* mku(int32* p) { produces *result; ensures aligned(result, 8); ensures result->w.p == p; }',
'mkb':'struct bb* mkb(int32* p) { produces *result; produces *result->in; ensures aligned(result, 8); ensures aligned(result->in, 8); ensures result->in->p == p; }',
'mka':'struct ar* mka(int32* p, int32* q) { produces *result; ensures aligned(result, 8); ensures result->p[0] == p; ensures result->p[1] == q; }',
'mkt':'struct two* mkt(int32* p, int32* q) { produces *result; ensures aligned(result, 8); ensures result->a.p == p; ensures result->b.p == q; }',
'mkpp':'int32** mkpp(int32* p) { produces *result; ensures aligned(result, 8); ensures *result == p; }',
'set':'void set(int32* a, int32 v) { owns *a; ensures *a == v; }',
'keep':'void keep(struct box* d, int32* p) { owns d->p; ensures d->p == p; }',
'inb':'void inb(struct box* d, int32 v) { views d->p; owns *d->p; ensures *d->p == v; }',
'vv':'void vv(struct box* d, int32 v) { owns d->v; ensures d->v == v; }',
'stg':'void stg(int32* p) { owns G; ensures G == p; }','wrg':'void wrg(int32 v) { views G; owns *G; ensures *G == v; }',
'ld':'int32* ld(struct box* d) { views d->p; ensures result == d->p; }','thr':'void thr(int32** a, int32 v) { views *a; owns **a; ensures **a == v; }',
'setl':'void setl(int32* a, int32 n, int32 v) { requires n > 0; owns a[0..n]; ensures a[0] == v; }',
'both':'void both(struct box* d, int32* q, int32 v) { owns *d; owns *q; ensures *q == v; ensures d->p == old(d->p); }',
'opq':'void opq(struct box* d) { owns *d; ensures d->p == old(d->p); }'}
import re
def c(n,b,t,f,sig='void',g=False,pre=''):
    s=''.join('extern '+v+'\n' for k,v in SP.items() if re.search(r'\b%s\('%k,b))
    for k,v in (('T',t),('F',f)): cfd('7722d',k+'_'+n,D+'int f(void) { %s }\n'%b,pre+s+'int32 f() { %sensures result == %d; }\n'%('owns G; ' if g else '',v))
X='int x = 1; int y = 2; '
M=X+'struct box *d = make(&x); '
c('base',M+'set(d->p, 7); set(d->p, 5); return x;',5,7)
c('store',M+'set(d->p, 7); *d->p = 5; return x;',5,7)
c('vself',M+'set(&d->v, 7); keep(d, &d->v); set(d->p, 5); return d->v;',5,7)
c('vself2',M+'set(d->p, 7); keep(d, &d->v); set(d->p, 5); return x;',7,5)
c('swap',M+'set(d->p, 7); keep(d, &y); set(d->p, 5); return x * 10 + y;',75,57)
c('swap2',M+'keep(d, &y); set(d->p, 7); keep(d, &x); set(d->p, 5); set(d->p, 6); return x * 10 + y;',67,12)
c('inb',M+'inb(d, 7); inb(d, 5); return x;',5,7)
c('inbv',M+'inb(d, 7); vv(d, 5); return x;',7,5)
c('vvinb',M+'set(d->p, 7); vv(d, 3); inb(d, 5); vv(d, 4); return x;',5,7)
c('ld',M+'int *q = ld(d); set(q, 7); set(q, 5); return x;',5,7)
c('ld2',M+'set(ld(d), 7); set(ld(d), 5); return x;',5,7)
c('ld3',M+'set(d->p, 7); *ld(d) = 5; return x;',5,7)
c('union',X+'struct ub *d = mku(&x); set(d->w.p, 7); set(d->w.p, 5); return x;',5,7)
c('unionv',X+'struct ub *d = mku(&x); set(d->w.p, 7); d->v = 5; return x;',7,5)
c('uself',X+'struct ub *d = mku(&x); set(&d->v, 7); d->w.p = &d->v; set(d->w.p, 5); return d->v;',5,7)
c('nest',X+'struct bb *d = mkb(&x); set(d->in->p, 7); set(d->in->p, 5); return x;',5,7)
c('nestst',X+'struct bb *d = mkb(&x); set(d->in->p, 7); *d->in->p = 5; return x;',5,7)
c('nestv',X+'struct bb *d = mkb(&x); set(d->in->p, 7); d->in->v = 5; return x;',7,5)
c('arr',X+'struct ar *d = mka(&x, &y); set(d->p[0], 7); set(d->p[1], 5); set(d->p[0], 6); return x * 10 + y;',65,75)
c('arrsame',X+'struct ar *d = mka(&x, &x); set(d->p[0], 7); set(d->p[1], 5); return x;',5,7)
c('arri',X+'struct ar *d = mka(&x, &x); int i = y - 1; set(d->p[0], 7); set(d->p[i], 5); return x;',5,7)
c('two',X+'struct two *d = mkt(&x, &y); set(d->a.p, 7); set(d->b.p, 5); return x * 10 + y;',75,72)
c('twosame',X+'struct two *d = mkt(&x, &x); set(d->a.p, 7); set(d->b.p, 5); return x;',5,7)
c('twosub',X+'struct two *d = mkt(&x, &y); struct box *e = &d->b; set(e->p, 7); set(e->p, 5); return y;',5,7)
c('twocpy',X+'struct two *d = mkt(&x, &y); set(d->a.p, 7); d->b = d->a; set(d->b.p, 5); return x;',5,7)
c('cpy',M+'struct box s = *d; set(s.p, 7); set(s.p, 5); return x;',5,7)
c('cpy2',M+'struct box s = *d; set(d->p, 7); set(s.p, 5); return x;',5,7)
c('pp',X+'int **a = mkpp(&x); set(*a, 7); set(*a, 5); return x;',5,7)
c('ppt',X+'int **a = mkpp(&x); thr(a, 7); thr(a, 5); return x;',5,7)
c('ppst',X+'int **a = mkpp(&x); thr(a, 7); **a = 5; return x;',5,7)
c('gl',M+'stg(d->p); set(d->p, 7); wrg(5); return x;',5,7,g=True)
c('gl2',M+'stg(&x); wrg(7); wrg(5); return x;',5,7,g=True)
c('gl3',M+'G = d->p; wrg(7); set(G, 5); return x;',5,7,g=True)
c('loop',M+'set(d->p, 7); for (int i = 0; i < 2; i++) { set(d->p, 5); } return x;',5,7)
c('loopst',M+'set(d->p, 7); for (int i = 0; i < 2; i++) { *d->p = 5 + i; } return x;',6,7)
c('loopw',M+'int i = 0; set(d->p, 7); while (i < 2) { set(d->p, i); i = i + 1; } return x;',1,7)
c('br',M+'set(d->p, 7); if (y == 2) { set(d->p, 5); } return x;',5,7)
c('br2',M+'set(d->p, 7); if (y == 2) { d->p = &y; } set(d->p, 5); return x * 10 + y;',75,55)
c('longa','int a[2]; a[0] = 1; a[1] = 2; struct box *d = make(&a[1]); set(d->p, 7); set(d->p, 5); return a[1];',5,7)
c('range',X+'struct box *d = make(&x); setl(d->p, 1, 7); setl(d->p, 1, 5); return x;',5,7)
c('both',M+'both(d, d->p, 7); both(d, d->p, 5); return x;',5,7)
c('both2',M+'both(d, &y, 7); both(d, &x, 5); return x * 10 + y;',57,17)
c('opq',M+'set(d->p, 7); opq(d); set(d->p, 5); return x;',5,7)
c('opq2',M+'set(d->p, 7); opq(d); return x;',7,5)
c('mems',M+'set(d->p, 7); *(int *)(void *)d->p = 5; return x;',5,7)
c('uc',M+'set(d->p, 1); *(unsigned char *)d->p = 5; return x;',5,1)
c('ptrlocal',X+'int *q = &y; int **a = &q; set(q, 7); *a = &x; set(q, 5); return x * 10 + y;',57,17)
c('ptrlocal2',X+'int *q = &y; int **a = mkpp(&x); q = *a; set(q, 7); set(q, 5); return x;',5,7)
c('cond',M+'set(d->p, 7); set(y == 2 ? d->p : &y, 5); return x;',5,7)
c('comma',M+'set(d->p, 7); set((y = 3, d->p), 5); return x + y;',8,10)
c('off',M+'set(d->p, 7); set(d->p + 0, 5); set(&d->p[0], 6); return x;',6,7)
c('cmpd',M+'set(d->p, 7); *d->p += 5; return x;',12,7)
c('inc',M+'set(d->p, 7); (*d->p)++; return x;',8,7)
c('dead','int y = 2; struct box *d; { int x = 1; d = make(&x); set(d->p, 7); set(d->p, 5); y = x; } return y;',5,7)
