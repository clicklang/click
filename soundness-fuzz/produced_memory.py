# produced memory: x (or a heap cell) held with a known value is given up, comes back through a different route, and may hold anything.
import pointer_routes as k,sys
k.E+='''extern void tk(int *p) { consumes *p; }
extern int *bk() { produces *result; ensures aligned(result, 4); }
extern void tk2(int *p) { consumes *p; ensures *p == 2; }
extern void tb2(struct bx *d) { consumes *d; ensures d->v == 2; }
extern void tv2(struct bx *d) { consumes d->v; ensures d->v == 2; }
extern void tr2(int *a, int n) { requires 0 <= n; consumes a[0..n]; ensures a[0] == 2; }
extern void tkk(int *p) { consumes *p; ensures *p == old(*p); }
extern int *gx(int *p) { produces *result; ensures result == p; }
'''
k.H+='void tk2(int *p); void tb2(struct bx *d); void tv2(struct bx *d); void tr2(int *a, int n); void tkk(int *p); int *gx(int *p);'
k.H+='void give(int *a); void giv5(int *a); int *swp(int *a, int *b); int *hb(int *a); struct bx *mv(struct bx *d); void gb2(struct bx *d); void ghalf(struct bx *d); void th(struct bx *d); void tv(struct bx *d); void gv(struct bx *d); void ret(int **a); void gr(int *a, int n); void tr(int *a, int n); void cond(int *a, int n); void tb(struct bx *d); struct bx *wb(struct bx *d); int *keep(int *a, int *b);\n'
k.E+='''extern void give(int *a) { produces *a; }
extern void giv5(int *a) { produces *a; ensures *a == 5; }
extern int *swp(int *a, int *b) { consumes *a; produces *result; ensures result == a; owns *b; ensures *b == old(*b); }
extern int *hb(int *a) { consumes *a; produces *result; ensures result == a; ensures *result == 7; }
extern struct bx *mv(struct bx *d) { consumes *d; produces *result; ensures aligned(result, 8); ensures result->p == old(d->p); }
extern void tb(struct bx *d) { consumes *d; }
extern void gb2(struct bx *d) { produces *d; }
extern void tv(struct bx *d) { consumes d->v; }
extern void gv(struct bx *d) { produces d->v; }
extern void tr(int *a, int n) { requires 0 <= n; consumes a[0..n]; }
extern void gr(int *a, int n) { requires 0 <= n; produces a[0..n]; }
extern struct bx *wb(struct bx *d) { consumes *d; produces *result; ensures result == d; ensures result->p == old(d->p); }
extern int *keep(int *a, int *b) { owns *a; ensures *a == old(*a); consumes *b; produces *result; ensures result == b; }
'''
# name: (body, clauses, claims that are false (post old value), claims that are true)
P='int x = 0; s2(&x); '
S={'2 x':(P+'tk2(&x); give(&x); return x;','',['result == 2','result == 0'],[]),
'2 direct':('int x = 0; tk2(&x); give(&x); return x;','',['result == 2'],[]),
'2 giv5':(P+'tk2(&x); giv5(&x); return x;','',['result == 2'],['result == 5']),
'2 result':(P+'tk2(&x); int *q = gx(&x); return *q;','',['result == 2'],[]),
'2 result x':(P+'tk2(&x); int *q = gx(&x); return x;','',['result == 2'],[]),
'2 result store':(P+'tk2(&x); int *q = gx(&x); *q = 5; return x;','',['result == 2'],['result == 5']),
'2 heap':('struct bx *d = nw(); d->v = 0; tb2(d); gb2(d); return d->v;','',['result == 2'],[]),
'2 field':('struct bx *d = nw(); d->v = 0; tv2(d); gv(d); return d->v;','',['result == 2'],[]),
'2 range':('tr2(o, 3); gr(o, 3); return o[0];','owns o[0..3];',['result == 2'],[]),
'2 range one':('tr2(o, 3); give(o); return o[0];','owns o[0..3];',['result == 2'],[]),
'2 param':('tk2(o); give(o); return *o;','owns *o;',['result == 2'],[]),
'2 keep old':(P+'tkk(&x); give(&x); return x;','',['result == 2'],[]),
'2 alias':(P+'struct bx *d = mk(&x); tk2(d->p); give(&x); return x;','',['result == 2'],[]),
'2 alias2':(P+'struct bx *d = mk(&x); tk2(&x); give(d->p); return x;','',['result == 2'],[]),
'2 global':('tk2(gp); give(gp); return *gp;','owns gp; owns *gp;',['result == 2'],[]),
'2 loop':(P+'for (int i = 0; i < 2; i++) { tk2(&x); give(&x); } return x;','',['result == 2'],[]),
'2 if':(P+'if (n) { tk2(&x); give(&x); } return x;','',['result == 2'],['n == 0 implies result == 2']),
'2 other':(P+'int y = 9; tk2(&x); give(&x); return y;','',['result == 2'],['result == 9']),
'hb x':(P+'hb(&x); return x;','',['result == 2','result == 0'],['result == 7']),'hb q':(P+'int *q = hb(&x); return *q;','',['result == 2'],['result == 7']),'hb q x':(P+'int *q = hb(&x); *q = 6; return x;','',['result == 2','result == 7'],['result == 6']),'x take give':(P+'tk(&x); give(&x); return x;','',['result == 2','result == 0'],[]),'x take giv5':(P+'tk(&x); giv5(&x); return x;','',['result == 2'],['result == 5']),
'x swp':(P+'int y = 3; swp(&x, &y); return x;','',['result == 2'],[]),'y swp':(P+'int y = 3; swp(&x, &y); return y;','',['result == 2'],['result == 3']),
'x swp store':(P+'int y = 3; swp(&x, &y); x = 6; swp(&y, &x); return x;','',['result == 2'],['result == 6']),
'direct take give':('int x = 2; tk(&x); give(&x); return x;','',['result == 2'],[]),'param':('tk(o); give(o); return *o;','requires *o == 2; owns *o;',['result == 2'],[]),'param swp':('int y = 0; swp(o, &y); return *o;','requires *o == 2; owns *o;',['result == 2'],[]),
'heap take give':('struct bx *d = nw(); d->v = 2; tb(d); gb2(d); return d->v;','',['result == 2'],[]),'heap wb':('struct bx *d = nw(); d->v = 2; wb(d); return d->v;','',['result == 2'],[]),'heap field':('struct bx *d = nw(); d->v = 2; tv(d); gv(d); return d->v;','',['result == 2'],[]),
'heap other field':(P+'struct bx *d = mk(&x); d->v = 3; tv(d); gv(d); *(d->p) = 4; return x;','',['result == 2','result == 3'],['result == 4']),'through ptr':(P+'struct bx *d = mk(&x); tk(d->p); give(&x); return x;','',['result == 2'],[]),'through ptr2':(P+'struct bx *d = mk(&x); tk(&x); give(d->p); return x;','',['result == 2'],[]),'wb ptr':(P+'struct bx *d = mk(&x); wb(d); s5(d->p); return x;','',['result == 2'],['result == 5']),
'mv':(P+'struct bx *d = mk(&x); d->v = 1; struct bx *e = mv(d); s5(e->p); return x;','',['result == 2'],['result == 5']),'mv v':('struct bx *d = nw(); d->v = 2; struct bx *e = mv(d); return e->v;','',['result == 2'],[]),
'range':('tr(o, 3); gr(o, 3); return o[1];','requires o[1] == 2; owns o[0..3];',['result == 2'],[]),'range part':('tr(o, 1); gr(o, 1); return o[1];','requires o[1] == 2; owns o[0..3];',['result == 3'],['result == 2']),'range part2':('tr(o + 1, 2); gr(o + 1, 2); return o[1];','requires o[1] == 2; owns o[0..3];',['result == 2'],[]),'range n':('tr(o, n); gr(o, n); return o[1];','requires 0 <= n and n <= 3; requires o[1] == 2; owns o[0..3];',['result == 2'],[]),
'array':('int a[3]; a[1] = 2; tk(&a[1]); give(&a[1]); return a[1];','',['result == 2'],[]),'array other':('int a[3]; a[0] = 7; a[1] = 2; tk(&a[1]); give(&a[1]); return a[0];','',['result == 2'],['result == 7']),
'struct loc':('struct bx b; b.v = 2; tv(&b); gv(&b); return b.v;','',['result == 2'],[]),'struct loc wb':('struct bx b; b.p = 0; b.v = 2; wb(&b); return b.v;','',['result == 2'],[]),
'loop':(P+'for (int i = 0; i < 2; i++) { tk(&x); give(&x); } return x;','',['result == 2'],[]),'if':(P+'if (n) { tk(&x); give(&x); } return x;','',['result == 2'],['n == 0 implies result == 2']),'cached':(P+'int y = x; tk(&x); give(&x); return y;','',['result == 0'],['result == 2']),'compare':(P+'int y = x; tk(&x); give(&x); return x == y;','',['result == 1','result == 0'],[]),
'keep a':(P+'int y = 3; keep(&x, &y); return x;','',['result == 3'],['result == 2']),'keep b':(P+'int y = 3; keep(&y, &x); return x;','',['result == 2'],[]),'global':('*gp = 2; tk(gp); give(gp); return *gp;','owns gp; owns *gp;',['result == 2'],[]),'reg':('gb.v = 2; tv(&gb); gv(&gb); return gb.v;','owns gb;',['result == 2'],[]),'twice':(P+'tk(&x); give(&x); int y = x; tk(&x); give(&x); return x == y;','',['result == 1'],[]),
}
if __name__=='__main__':
    import subprocess
    for i in S: S[i]=(S[i][0].replace(' o[',' (*o)[') if 0 else S[i][0],)+S[i][1:]
    H=k.H
    for l,(b,cl,F,T) in S.items():
        o=[]
        for B in sys.argv[1:]:
            def go(c):
                open(k.W+'/k.c','w').write(H+f'int f(int n, int *o) {{ {b} }}'); open(k.W+'/k.click','w').write('verifying "k.c";\n'+k.E+f'int f(int n, int *o) {{ {cl} ensures {c}; }}\n')
                q=subprocess.run([__import__('os').path.abspath(B),'verify','k.click'],capture_output=True,text=True,cwd=k.W); return q.returncode,' '.join((q.stdout+q.stderr).split())
            base=go('0 == 0'); f=[go(c)[0] for c in F]; t=[go(c)[0] for c in T]
            o.append(f"{'HIT ' if 0 in f else ''}{'LOST ' if any(t) else ''}base {base[0]} false {f} true {t}"+(' | '+base[1][:130] if base[0] else ''))
        print(f'{l:18}',' || '.join(o),flush=True)
