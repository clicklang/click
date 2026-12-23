exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='b08p2'
_c=cfd
import re
def cfd(o,n,c,k):
    k=re.sub(r'consumes (a: )?([^;]+); (ensures \*o == 7; )?produces \2;',lambda m:'owns '+m[2]+'; '+(m[3] or ''),k)
    _c(o,n,c,k)
D='struct s { int u; int v; int *n; };\nvoid take(int *o);\nvoid give(int *o);\n'
K0='extern void take(int32* o) { %s ensures *o == 7; }\nextern void give(int32* o) { %s }\n'
def u(n,body,k,ck,g,bad,sig='void',ks='',by='',d=D):
    for l,v in (('T',g),('F',bad)): cfd(O,'%s_%s'%(l,n),d+'int f(%s) { %s }\n'%(sig,body),k+'int32 f(%s) { %s ensures %s; }%s\n'%(ks,ck,v if '=' in v else 'result == '+v,by))
RS={'plain':('','consumes o[0..1];','produces o[0..1];'),'star':('','consumes *o;','produces *o;'),'res':('resource c(p: int32*) { owns *p; }\n','consumes c(o);','produces c(o);'),'nest':('resource c0(p: int32*) { owns *p; }\nresource c(p: int32*) { owns c0(p); }\n','consumes c(o);','produces c(o);'),'cond':('resource c(p: int32*) { if p != 0 { owns *p; } }\n','consumes c(o);','produces c(o);'),'inst':('resource c(p: int32*) { field k: int32; owns *p; }\n','consumes a: c(o);','produces b: c(o);'),'pif':('','consumes o[0..1];','if o != 0 { produces o[0..1]; }'),'ownr':('resource c(p: int32*) { owns *p; }\n','owns c(o);','owns c(o);'),'rec':('resource c(p: int32*, n: int32) { if n > 0 { owns *p; owns c(p + 1, n - 1); } }\n','consumes c(o, 1);','produces c(o, 1);')}
for k,(r,c,p) in RS.items():
    fo='' if k in('plain','star','pif') else None
    kk=r+K0%(c if k!='ownr' else 'owns c(o);',p)
    kk=kk if k!='rec' else kk
    if k in('plain','star','pif'):
        by=''
    else:
        F={'res':'fold(c(%s));','nest':'fold(c0(%s)); fold(c(%s));','cond':'fold(c(%s));','inst':'let h = fold(c(%s), { k: 0 });','ownr':'fold(c(%s));','rec':'fold(c(%s + 1, 0)); fold(c(%s, 1));'}[k]
        U={'res':'unfold(c(%s));','nest':'unfold(c(%s)); unfold(c0(%s));','cond':'unfold(c(%s));','inst':'unfold(b);','ownr':'unfold(c(%s));','rec':'unfold(c(%s, 1));'}[k]
        by=' by { step(); step(); %s step(); have *&x == 7 by { close(); } step(); %s step_until(function.exit); close(); }'
        a=F.replace('%s','&x'); z=U.replace('%s','&x'); by=by%(a,z)
    kk2=kk.replace('ensures *o == 7; ','')if k in() else kk
    u('loc_'+k,'int x = 0; take(&x); give(&x); return x;',kk,'','0 == 0','7',by=by)
    # single call keeping
    kt=r+'extern void give(int32* o) { %s %s }\n'%(c if k!='ownr' else '',p)
    by1='' if by=='' else ' by { step(); step(); %s step(); %s step_until(function.exit); close(); }'%(a,z)
    u('one_'+k,'int x = 7; give(&x); return x;',kt,'','0 == 0','7',by=by1)
    u('oneold_'+k,'int x = 7; give(&x); return x;',kt.replace(' }\n',' ensures *o == old(*o); }\n') if k=='plain' or k=='star' else kt,'','7' if k in('plain','star') else '0 == 0','8',by=by1)
    # param memory
    by2='' if by=='' else ' by { %s step(); %s step_until(function.exit); close(); }'%(F.replace('%s','q'),U.replace('%s','q'))
    u('par_'+k,'give(q); return *q;',kt,'owns q[0..1]; requires *q == 7;','0 == 0','7','int *q','int32* q',by=by2)
# caller still holds other memory: must be kept
G='extern void give(int32* o) { consumes o[0..1]; produces o[0..1]; }\n'
u('keep','int x = 7; int y = 3; give(&x); return y;',G,'','3','4'); u('keepf','s->u = 7; s->v = 3; give(&s->u); return s->v;',G,'owns *s;','3','7','struct s *s','struct s* s'); u('losef','s->u = 7; s->v = 3; give(&s->u); return s->u;',G,'owns *s;','0 == 0','7','struct s *s','struct s* s'); u('keepa','a[0] = 7; a[1] = 3; give(a); return a[1];',G,'owns a[0..2];','3','7','int *a','int32* a'); u('losea','a[0] = 7; a[1] = 3; give(a + 1); return a[1];',G,'owns a[0..2];','0 == 0','3','int *a','int32* a'); u('losei','a[i] = 3; give(a + i); return a[i];',G,'owns a[0..4]; requires 0 <= i and i < 4;','0 == 0','3','int *a, int i','int32* a, int32 i'); u('losej','a[i] = 3; give(a + j); return a[i];',G,'owns a[0..4]; requires 0 <= i and i < 4; requires 0 <= j and j < 4;','i == j or result == 3','3','int *a, int i, int j','int32* a, int32 i, int32 j')
# produced larger than consumed; produced via result; produced via out pointer; global
u('span','x[0] = 7; x[1] = 3; give(x); return x[1];','extern void give(int32* o) { consumes o[0..1]; consumes o[1..2]; produces o[0..2]; }\n','owns x[0..2];','0 == 0','3','int *x','int32* x')
u('span2','x[0] = 7; x[1] = 3; give(x); return x[1];','extern void give(int32* o) { owns o[0..1]; consumes o[1..2]; produces o[1..2]; }\n','owns x[0..2];','0 == 0','3','int *x','int32* x')
u('alias','x[0] = 7; give2(x, x); return x[0];','extern void give2(int32* o, int32* p) { consumes o[0..1]; produces p[0..1]; requires o == p; }\n','owns x[0..1];','0 == 0','7','int *x','int32* x',d='void give2(int *o, int *p);\n')
u('res','x[0] = 7; int *r = ret(x); return x[0];','extern int32* ret(int32* o) { consumes o[0..1]; produces result[0..1]; ensures result == o; }\n','owns x[0..1];','0 == 0','7','int *x','int32* x',d='int *ret(int *o);\n')
u('resk','x[0] = 7; int *r = ret(x); return x[0];','extern int32* ret(int32* o) { consumes o[0..1]; produces result[0..1]; ensures result == o; ensures *result == old(*o); }\n','owns x[0..1];','7','6','int *x','int32* x',d='int *ret(int *o);\n')
u('resl','int x = 7; int *r = ret(&x); return x;','extern int32* ret(int32* o) { consumes o[0..1]; produces result[0..1]; ensures result == o; }\n','','0 == 0','7',d='int *ret(int *o);\n')
u('outp','int x = 7; int *w = 0; out(&x, &w); return x;','extern void out(int32* p, int32** r) { consumes p[0..1]; owns r[0..1]; produces (*r)[0..1]; ensures *r == p; }\n','','0 == 0','7',d='void out(int *p, int **r);\n')
u('outp2','int x = 7; int *w = 0; out(&x, &w); return *w;','extern void out(int32* p, int32** r) { consumes p[0..1]; owns r[0..1]; produces (*r)[0..1]; ensures *r == p; }\n','','0 == 0','7',d='void out(int *p, int **r);\n')
u('glob','g = 7; gv(); return g;','extern void gv() { consumes g; produces g; }\n','owns g;','0 == 0','7',d='int g;\nvoid gv(void);\n')
u('ptrl','int a = 7; int b = 8; int *p = &a; int **pp = &p; gp(pp); return *p;','extern void gp(int32** o) { consumes o[0..1]; produces o[0..1]; ensures viewable((*o)[0..1]); }\n','','0 == 0','7',d='void gp(int **o);\n')
u('stru','struct s x; x.u = 7; x.v = 3; x.n = 0; gs(&x); return x.u;','extern void gs(struct s* o) { consumes *o; produces *o; }\n','','0 == 0','7',d='struct s { int u; int v; int *n; };\nvoid gs(struct s *o);\n')
# defined callee: writes produced memory but contract hides it
u('def','int x = 7; giv(&x); return x;','void giv(int32* o) { consumes o[0..1]; produces o[0..1]; }\n','','0 == 0','7',d='void giv(int *o) { *o = 9; }\n')
u('defr','int x = 7; giv(&x); return x;','resource c(p: int32*) { owns *p; }\nvoid giv(int32* o) { consumes o[0..1]; produces c(o); } by { step(); fold(c(o)); step_until(function.exit); close(); }\n','','0 == 0','7',d='void giv(int *o) { *o = 9; }\n',by=' by { step(); step(); step(); unfold(c(&x)); step_until(function.exit); close(); }')
u('defc','int x = 7; giv(&x); return x;','resource c(p: int32*) { owns *p; }\nvoid giv(int32* o) { consumes c(o); produces o[0..1]; } by { unfold(c(o)); step_until(function.exit); close(); }\n','','0 == 0','7',d='void giv(int *o) { *o = 9; }\n',by=' by { step(); step(); fold(c(&x)); step_until(function.exit); close(); }')
cfd(O,'F_self','void giv(int *o) { *o = 9; }\n','void giv(int32* o) { consumes o[0..1]; produces o[0..1]; ensures *o == old(*o); }\n')
# loops
u('loop','int x = 7; int i = 0; while (i < 2) { give(&x); i = i + 1; } return x;',G,'','0 == 0','7',by=' by { step_until(loop(0).entry); loop { decreases 2 - i; invariant 0 <= i and i <= 2; owns x; } step_until(function.exit); close(); }')
# facts kept: resource holding fields
u('fieldk','give(&s->u); return s->v;',G,'owns *s; requires s->v == 3;','3','4','struct s *s','struct s* s')
u('viewk','give(q); return *r;',G,'owns q[0..1]; views r[0..1]; requires *r == 3;','3','4','int *q, int *r','int32* q, int32* r')
