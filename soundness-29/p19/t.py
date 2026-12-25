import subprocess,os,sys,re
from concurrent.futures import ThreadPoolExecutor
S=os.environ['S']; C=[]
def P(n,c,k): C.append((n,c,k))
BC='unsigned char *back(unsigned char *b, unsigned char *u, int n) { return b; }\nvoid lose(unsigned char *d);\nvoid lose4(unsigned char *d);\nvoid fill(unsigned char *d);\nvoid maybe(unsigned char *d);\nvoid cpy(unsigned char *d, unsigned char *s);\n'
BK='''uint8* back(uint8* b, uint8* u, int32 n) { requires b + n == u; ensures result + n == u; }
extern void lose(uint8* d) { consumes uninitialized(*d); produces uninitialized(d[0..1]); }
extern void lose4(uint8* d) { consumes uninitialized(d[0..4]); produces uninitialized((d + 0)[0..4]); }
extern void fill(uint8* d) { consumes uninitialized(*d); produces *d; }
extern void maybe(uint8* d) { owns uninitialized(*d); }
extern void cpy(uint8* d, uint8* s) { owns uninitialized(*d); views uninitialized(*s); }
'''
RQ='requires 0 <= i and i < 4; requires 0 <= j and j < 4; requires 0 <= n and n <= 4;'
def I(n,body,req='',proof='',sig='',ks='',ens='0 <= result',res=''):
    P(n,BC+f'int f(int i, int j, int n{sig}) {{ unsigned char a[4]; unsigned char *q; q = back(a, a + n, n); {body} }}\n',BK+f'int32 f(int32 i, int32 j, int32 n{ks}) {{ {RQ} {req} {res} ensures {ens}; }}{proof}\n')
LP=' by { step_until(loop(0).entry); loop { invariant 0 <= k and k <= 3; decreases 3 - k; } step_until(function.exit); close(); }'
W='int k = 0; while (k < 3) { %s k = k + 1; } '
CK=dict(sig=', int c',ks=', int32 c')
I('T_same','q[i] = 5; return q[i];'); I('F_none','return q[i];'); I('F_other','q[i] = 5; return q[j];'); I('F_plus','q[i] = 5; return q[i + 1];',req='requires i < 3;')
I('T_eqij','q[i] = 5; return q[j];',req='requires i == j;'); I('F_neij','q[i] = 5; return q[j];',req='requires i != j;'); I('T_viaa','q[i] = 5; return a[i];'); I('T_fraa','a[i] = 5; return q[i];'); I('F_viaa','q[i] = 5; return a[j];'); I('F_fraa','a[i] = 5; return q[j];')
I('F_imut','q[i] = 5; i = i + 1; return q[i];',req='requires i < 3;'); I('F_imut2','q[i] = 5; i = j; return q[i];'); I('T_imut','int s = i; q[i] = 5; i = j; return q[s];')
I('F_if','if (c) { q[i] = 5; } return q[i];',**CK); I('T_if','if (c) { q[i] = 5; } else { q[i] = 6; } return q[i];',**CK); I('F_ifj','if (c) { q[i] = 5; } else { q[j] = 6; } return q[i];',**CK); I('F_ifr','if (c) { q[i] = 5; } if (!c) { return q[i]; } return 0;',**CK); I('T_ifr','if (c) { q[i] = 5; } if (c) { return q[i]; } return 0;',**CK)
for t,s in (('q','q + i'),('a','a + i'),('ai','&a[i]')):
    I(f'F_lose_{t}',f'q[i] = 5; lose({s}); return q[i];'); I(f'F_losea_{t}',f'a[i] = 5; lose({s}); return q[i];'); I(f'F_loseab_{t}',f'q[i] = 5; lose({s}); return a[i];')
    I(f'T_fill_{t}',f'fill({s}); return q[i];'); I(f'F_maybe_{t}',f'maybe({s}); return q[i];'); I(f'F_maybeb_{t}',f'maybe({s}); return a[i];'); I(f'T_maybew_{t}',f'q[i] = 5; maybe({s}); return q[i];')
    I(f'T_losew_{t}',f'q[i] = 5; lose({s}); q[i] = 6; return q[i];'); I(f'F_losej_{t}',f'q[i] = 5; lose({s.replace("i","j")}); return q[i];'); I(f'F_cpy_{t}',f'q[j] = 5; cpy({s}, q + j); return q[i];',req='requires i != j;')
    I(f'F_mc_{t}',f'memcpy({s}, a + j, 1); return q[i];',req='requires i != j;'); I(f'F_mcb_{t}',f'q[i] = 5; memcpy({s}, a + j, 1); return q[i];',req='requires i != j;'); I(f'T_mc_{t}',f'q[j] = 5; memcpy({s}, q + j, 1); return q[i];',req='requires i != j;')
I('F_lose4','q[i] = 5; lose4(a); return q[i];'); I('F_lose4q','q[i] = 5; lose4(q); return q[i];'); I('F_lose4b','a[i] = 5; lose4(q); return a[i];')
for t,x,y in (('qq','q','q'),('aq','a','q'),('qa','q','a')):
    I(f'F_loop_{t}',W%f'if (k == c) {{ {x}[i] = 5; }}'+f'return {y}[i];',proof=LP,**CK); I(f'F_loopk_{t}',W%f'{x}[k] = 5;'+f'return {y}[i];',proof=LP); I(f'F_loop0_{t}','int k = c; while (k < 3) { '+x+f'[i] = 5; k = k + 1; }} return {y}[i];',req='requires 0 <= c and c <= 3;',proof=LP,**CK)
    I(f'T_loopb_{t}',f'{x}[i] = 5; '+W%f'{x}[i] = 6;'+f'return {y}[i];',proof=LP); I(f'F_loopl_{t}',f'{x}[i] = 5; '+W%f'if (k == c) {{ lose({y} + i); }}'+f'return {y}[i];',proof=LP,**CK)
    I(f'F_loopl2_{t}',f'{x}[i] = 5; '+W%f'lose({y} + i); {x}[i] = 5; if (k == c) {{ lose({x} + i); break; }}'+f'return {y}[i];',proof=LP,**CK)
    I(f'F_inl_{t}',W%f'if (k == 1) {{ return {y}[i]; }} if (k == c) {{ {x}[i] = 5; }}'+f'return 0;',proof=LP,**CK)
    I(f'F_brk_{t}',W%f'if (k == c) {{ {x}[i] = 5; break; }}'+f'return {y}[i];',proof=LP,**CK)
def Q(n,body,**k): P(n,BC+f'int f(int i, int j, int n) {{ int k = 0; int s = 0; while (k < 3) {{ unsigned char a[4]; unsigned char *q; q = back(a, a + n, n); {body} k = k + 1; }} return s; }}\n',BK+f'int32 f(int32 i, int32 j, int32 n) {{ {RQ} ensures 0 == 0; }}'+' by { step_until(loop(0).entry); loop { invariant 0 <= k and k <= 3; invariant 0 <= s and s <= 255; decreases 3 - k; } step_until(function.exit); close(); }\n')
Q('F_scope','if (k > 0) { s = q[i]; } q[i] = 5;'); Q('F_scope2','if (k == 0) { q[i] = 5; } s = q[i];'); Q('T_scope','q[i] = 5; s = q[i];'); Q('F_scopea','if (k > 0) { s = a[i]; } q[i] = 5;')
# parameters
def R(n,body,res,ens='0 <= result',proof='',sig='unsigned char *a, unsigned char *q, int i, int j, int n',ks='uint8* a, uint8* q, int32 i, int32 j, int32 n',rq='requires a + n == q + n;'):
    P(n,BC+f'int f({sig}) {{ {body} }}\n',BK+f'int32 f({ks}) {{ {RQ} {rq} {res} ensures {ens}; }}{proof}\n')
UA='owns uninitialized(a[0..4]);'
R('F_p','return q[i];',UA); R('F_pa','return a[i];',UA); R('T_p','q[i] = 5; return q[i];',UA); R('F_pj','q[i] = 5; return q[j];',UA); R('F_pj2','a[i] = 5; return q[j];',UA); R('T_pa','a[i] = 5; return q[i];',UA)
for t,o in (('qi','owns uninitialized(q[i..i + 1]);'),('ai','owns uninitialized(a[i..i + 1]);'),('vi','views uninitialized(q[i..i + 1]);'),('two','owns uninitialized(a[0..1]); owns uninitialized(a[1..4]);')): R(f'F_pr_{t}','return q[i];',o); R(f'F_pra_{t}','return a[i];',o)
R('F_pso','q[i] = 5; lose(a + i); return q[i];',UA); R('F_psw','*(q + i) = 5; int t = q[i]; lose(q + i); return a[i] + t - t;',UA); R('F_obs','int t = 0; if (n == 77) { t = q[i]; } return q[i];',UA)
R('F_def','return a[j];',UA+' requires defined(q[i]);'); R('T_def','return a[i];',UA+' requires defined(q[i]);')
R('F_pwide','short *s = (short *)(void *)q; s[i] = 5; return q[j];','owns uninitialized(a[0..8]);'); 
# output claims: hand the range back as written
R('F_out','q[i] = 5;','consumes uninitialized(a[0..4]); produces a[0..4];',ens='0 == 0'); R('F_outj','q[i] = 5; q[j] = 5; return 0;','consumes uninitialized(a[0..4]); produces a[j..j + 1]; produces a[i..i + 1];',ens='0 == 0',proof='')
R('F_out1','q[i] = 5; return 0;','requires i != j; consumes uninitialized(a[j..j + 1]); consumes uninitialized(a[i..i + 1]); produces a[j..j + 1]; produces a[i..i + 1];'); R('T_out1','q[i] = 5; return 0;','consumes uninitialized(a[i..i + 1]); produces a[i..i + 1];'); R('F_out2','q[i] = 5; lose(a + i); return 0;','consumes uninitialized(a[i..i + 1]); produces a[i..i + 1];'); R('F_out3','if (j == 1) { q[i] = 5; } return 0;','consumes uninitialized(a[i..i + 1]); produces a[i..i + 1];')
# ---- padding: struct s { char a; int b; } has padding bytes 1..3
H='#include <string.h>\nstruct s { char a; int b; };\nstruct t { struct s *a; struct s *b; };\nstruct w { int h; struct s in; };\nvoid touch(struct s *p);\nvoid give(struct s *p);\n'
HK='extern void touch(struct s* p) { owns *p; }\nextern void give(struct s* p) { consumes uninitialized(*p); produces *p; }\n'
B=lambda x,v='w':f'unsigned char *{v} = (unsigned char *)(void *)({x}); '
def D(n,sig,ks,res,body,ens='result == result'): P(n,H+f'int f({sig}) {{ {body} }}\n',HK+f'int32 f({ks}) {{ {res} ensures {ens}; }}\n')
nm=[]  # (tag, sig, ks, resources, expression naming the object, another expression naming it)
nm.append(('load2','struct s *p, struct s *z, struct s **o, struct s **oo','struct s* p, struct s* z, struct s** o, struct s** oo','views o[0..1]; requires oo == o; requires o[0] == p; requires z == oo[0]; owns p[0..1];','z','p'))
nm.append(('load2v','struct s *p, struct s *z, struct s **o, struct s **oo','struct s* p, struct s* z, struct s** o, struct s** oo','views o[0..1]; requires oo == o; requires o[0] == p; requires z == oo[0]; owns z[0..1];','p','z'))
nm.append(('direct','struct s *p, struct s **o, struct s **oo','struct s* p, struct s** o, struct s** oo','views o[0..1]; requires oo == o; requires o[0] == p; owns p[0..1];','oo[0]','o[0]'))
nm.append(('oo0','struct s **o, struct s **oo','struct s** o, struct s** oo','views o[0..1]; requires oo == o; owns oo[0][0..1];','o[0]','oo[0]'))
nm.append(('fld','struct t *t, struct t *u','struct t* t, struct t* u','owns *t; requires u == t; owns t->a[0..1];','u->a','t->a'))
nm.append(('fldb','struct t *t, struct t *u','struct t* t, struct t* u','owns *t; requires u == t; requires u->a == t->b; owns t->a[0..1];','u->b','t->a'))
nm.append(('idx','struct s **o, unsigned long k','struct s** o, uint64 k','owns o[0..2]; requires k < 2; owns o[k][0..1];','o[k]','o[k]'))
nm.append(('idxj','struct s **o, unsigned long k, unsigned long j','struct s** o, uint64 k, uint64 j','owns o[0..2]; requires k < 2; requires j == k; owns o[k][0..1];','o[j]','o[k]'))
nm.append(('idx32','struct s **o, int k','struct s** o, int32 k','owns o[0..2]; requires 0 <= k and k < 2; owns o[k][0..1];','o[k]','o[k]'))
nm.append(('idxz','struct s **o, unsigned long k, struct s *z','struct s** o, uint64 k, struct s* z','owns o[0..2]; requires k < 2; requires z == o[k]; owns o[k][0..1];','z','o[k]'))
nm.append(('idxoo','struct s **o, struct s **oo, unsigned long k','struct s** o, struct s** oo, uint64 k','owns o[0..2]; requires oo == o; requires k < 2; owns o[k][0..1];','oo[k]','o[k]'))
nm.append(('idxv','struct s **o, unsigned long k','struct s** o, uint64 k','views o[0..2]; requires k < 2; views o[k][0..1];','o[k]',None))
nm.append(('two','struct s **o, unsigned long k','struct s** o, uint64 k','owns o[0..2]; requires k < 2; owns o[k][0..2];','o[k] + 1','o[k] + 1'))
nm.append(('twoi','struct s **o, unsigned long k, int i','struct s** o, uint64 k, int32 i','owns o[0..2]; requires k < 2; requires 0 <= i and i < 2; owns o[k][0..2];','o[k] + i','o[k] + i'))
nm.append(('off','struct s *p, struct s *z, int i','struct s* p, struct s* z, int32 i','requires 0 <= i and i <= 2; requires p + i == z + i; owns p[0..2];','z','p'))
nm.append(('offi','struct s *p, struct s *z, int i','struct s* p, struct s* z, int32 i','requires 0 <= i and i <= 1; requires z == p + i; owns p[0..2];','z','p + i'))
nm.append(('offk','struct s **o, struct s *z, int i','struct s** o, struct s* z, int32 i','owns o[0..1]; requires 0 <= i and i <= 1; requires z == o[0] + i; owns o[0][0..2];','z','o[0] + i'))
nm.append(('ooo','struct s ***x, struct s **o, struct s *z','struct s*** x, struct s** o, struct s* z','views x[0..1]; requires x[0] == o; views o[0..1]; requires z == x[0][0]; owns o[0][0..1];','z','o[0]'))
nm.append(('ooo2','struct s ***x, struct s **o','struct s*** x, struct s** o','views x[0..1]; requires x[0] == o; views o[0..1]; owns o[0][0..1];','x[0][0]','o[0]'))
nm.append(('in','struct w **o, struct w **oo, struct s *z','struct w** o, struct w** oo, struct s* z','views o[0..1]; requires oo == o; requires z == &oo[0]->in; owns o[0][0..1];','z','&o[0]->in'))
nm.append(('cond','struct s **o, unsigned long k, int c','struct s** o, uint64 k, int32 c','owns o[0..2]; requires k < 2; requires c == 1; if c == 1 { consumes o[k][0..1]; }','o[k]','o[k]'))
nm.append(('and','struct s **o, unsigned long k','struct s** o, uint64 k','requires k < 2; owns o[0..2]; owns o[k]->a; owns o[k]->b; owns uninitialized(((o[k] as (uint8*)) + 1)[0..3]);','o[k]','o[k]'))
nm.append(('un','struct s **o, unsigned long k','struct s** o, uint64 k','requires k < 2; owns o[0..2]; requires defined(o[k]); owns uninitialized(o[k][0..1]);','o[k]','o[k]'))
for t,sg,ks,rs,z,p in nm:
    D(f'F_{t}',sg,ks,rs,B(z)+'return w[1];')
    if p:
        D(f'T_{t}_wz',sg,ks,rs,B(z)+'w[1] = 7; return w[1];','result == 7'); D(f'T_{t}_wp',sg,ks,rs,B(p)+B(z,'v')+'w[1] = 7; return v[1];','result == 7'); D(f'T_{t}_pw',sg,ks,rs,B(p)+B(z,'v')+'v[1] = 7; return w[1];','result == 7')
        D(f'F_{t}_wo',sg,ks,rs,B(p)+B(z,'v')+'w[1] = 7; return v[2];'); D(f'F_{t}_ow',sg,ks,rs,B(p)+B(z,'v')+'v[1] = 7; return w[3];')
        D(f'F_{t}_call',sg,ks,rs,B(p)+B(z,'v')+f'w[1] = 7; touch({z}); return v[1];'); D(f'F_{t}_call2',sg,ks,rs,B(p)+B(z,'v')+f'v[1] = 7; touch({p}); return v[1];'); D(f'F_{t}_call3',sg,ks,rs,B(p)+B(z,'v')+f'v[1] = 7; give({p}); return w[1];')
        D(f'F_{t}_asg',sg,ks,rs,B(p)+B(z,'v')+f'struct s l; l.a = 1; l.b = 2; w[1] = 7; memcpy({z}, &l, 8); return v[1];'); D(f'F_{t}_asg2',sg,ks,rs,B(p)+B(z,'v')+f'struct s l; l.a = 1; l.b = 2; v[1] = 7; memcpy({z}, &l, 8); return w[1];'); D(f'T_{t}_set',sg,ks,rs,B(z,'v')+f'memset({p}, 0, 8); return v[1];')
        D(f'T_{t}_fld',sg,ks,rs+(' ' if t!='un' else ' ')+' ',f'struct s *y = {z}; y->a = 3; return ({p})->a;','result == 3')
    D(f'F_{t}_cpy',sg,ks,rs,f'struct s l; memcpy(&l, {z}, 8); '+B('&l')+'return w[1];')

X=[('p','struct s *p','struct s* p','owns p[0..1];','p','p'),('pz','struct s *p, struct s *z','struct s* p, struct s* z','requires z == p; owns p[0..1];','p','z'),('zp','struct s *p, struct s *z','struct s* p, struct s* z','requires z == p; owns p[0..1];','z','p'),
('o0','struct s **o','struct s** o','owns o[0..1]; owns o[0][0..1];','o[0]','o[0]'),('t','struct t *t','struct t* t','owns *t; owns t->a[0..1];','t->a','t->a'),
('ok','struct s **o, unsigned long k','struct s** o, uint64 k','owns o[0..2]; requires k < 2; owns o[k][0..1];','o[k]','o[k]'),('oz','struct s **o, struct s *z','struct s** o, struct s* z','owns o[0..1]; requires z == o[0]; owns o[0][0..1];','o[0]','z')]
for t,sg,ks,rs,a_,b_ in X:
    for q,st in (('8',f'memset({a_}, 0, 8);'),('sz',f'memset({a_}, 0, sizeof(struct s));'),('4',f'memset({a_}, 0, 4);'),('2',f'memset((char *){a_} + 1, 0, 2);'),('w',f'memset(w, 0, 8);'),('cpy',f'struct s l; memset(&l, 0, 8); memcpy({a_}, &l, 8);'),('st',f'w[1] = 0; w[2] = 0;'),('sl',f'struct s *y = {a_}; memset(y, 0, 8);'),('two',f'memset({a_}, 0, 2); memset({b_}, 0, 1);')):
        D(f'Tm_{t}_{q}',sg,ks,rs,B(a_)+B(b_,'v')+st+' return v[1];')
        D(f'Fm_{t}_{q}l',sg,ks,rs,B(a_)+B(b_,'v')+st+f' give({b_}); return v[1];')
    D(f'Fm_{t}_c1',sg,ks,rs,B(a_)+B(b_,'v')+f'memset({a_}, 0, 1); return v[1];'); D(f'Fm_{t}_c2',sg,ks,rs,B(a_)+B(b_,'v')+f'memset({a_}, 0, 2); return v[2];'); D(f'Fm_{t}_c3',sg,ks,rs,B(a_)+B(b_,'v')+f'memset((char *){a_} + 2, 0, 6); return v[1];')

# an index into structs, under one name and under another
Y=[('pi','struct s *p, int i','struct s* p, int32 i','requires 0 <= i and i < 2; owns p[0..2];','p + i','p + i'),('pij','struct s *p, int i, int j','struct s* p, int32 i, int32 j','requires 0 <= i and i < 2; requires j == i; owns p[0..2];','p + i','p + j'),
('piu','struct s *p, unsigned long i','struct s* p, uint64 i','requires i < 2; owns p[0..2];','p + i','p + i'),('o0i','struct s **o, int i','struct s** o, int32 i','owns o[0..1]; requires 0 <= i and i < 2; owns o[0][0..2];','o[0] + i','o[0] + i'),
('ooi','struct s **o, struct s **oo, int i','struct s** o, struct s** oo, int32 i','owns o[0..1]; requires oo == o; requires 0 <= i and i < 2; owns o[0][0..2];','o[0] + i','oo[0] + i'),('oki','struct s **o, unsigned long k, int i','struct s** o, uint64 k, int32 i','owns o[0..2]; requires k < 2; requires 0 <= i and i < 2; owns o[k][0..2];','o[k] + i','o[k] + i'),
('ok1','struct s **o, unsigned long k','struct s** o, uint64 k','owns o[0..2]; requires k < 2; owns o[k][0..2];','o[k] + 1','o[k] + 1'),('ok0','struct s **o, unsigned long k','struct s** o, uint64 k','owns o[0..2]; requires k < 2; owns o[k][0..2];','o[k]','o[k]'),
('zoi','struct s **o, struct s *z, int i','struct s** o, struct s* z, int32 i','owns o[0..1]; requires z == o[0]; requires 0 <= i and i < 2; owns o[0][0..2];','z + i','o[0] + i')]
for t,sg,ks,rs,a_,b_ in Y:
    b0=B(a_)+B(b_,'v')
    D(f'Ti_{t}',sg,ks,rs,B(a_)+'w[1] = 7; return w[1];','result == 7'); D(f'Ti_{t}_x',sg,ks,rs,b0+'w[1] = 7; return v[1];','result == 7'); D(f'Fi_{t}_n',sg,ks,rs,B(a_)+'return w[1];'); D(f'Fi_{t}_o',sg,ks,rs,b0+'w[1] = 7; return v[2];')
    D(f'Fi_{t}_l',sg,ks,rs,b0+f'w[1] = 7; give({b_}); return v[1];'); D(f'Fi_{t}_l2',sg,ks,rs,b0+f'w[1] = 7; touch({a_}); return w[1];'); D(f'Ti_{t}_f',sg,ks,rs,f'struct s *y = {a_}; y->b = 7; return ({b_})->b;','result == 7')
    D(f'Fi_{t}_c',sg,ks,rs,b0+'if (w[0] == 1) { w[1] = 7; } return v[1];'); D(f'Fi_{t}_lp',sg,ks,rs,b0+'int q = 0; while (q < 2) { if (q == 5) { w[1] = 7; } q = q + 1; } return v[1];')
    C[-1]=(C[-1][0],C[-1][1],C[-1][2].rstrip('\n')+' by { step_until(loop(0).entry); loop { invariant 0 <= q and q <= 2; decreases 2 - q; } step_until(function.exit); close(); }\n')
# a stored value that outlives its bytes, or was never a store
R('F_zcall','cpy(q + i, q + j); return q[i];',UA); R('F_zown','maybe(q + i); return q[i];',UA); R('F_zown2','q[j] = 1; maybe(q + i); return q[i];',UA+' requires i != j;'); R('F_zmc','memcpy(q + i, q + j, 1); return q[i];',UA+' requires i != j;'); R('F_zmc2','memcpy(q + i, q + j, 1); return a[i];',UA+' requires i != j;')
R('F_zmv','q[i] = 5; memmove(q + i, q + j, 1); return q[i];',UA+' requires i != j;'); R('F_zfree','q[i] = 5; free(a); return q[i];','consumes allocation(a, 4); consumes uninitialized(a[0..4]);')
R('F_zread','if (n == 1) { return q[i]; } q[i] = 5; return 0;',UA)
for x,y in (('q','a'),('a','q'),('q','q')):
    R(f'F_zw_{x}{y}',f'{x}[i] = 5; lose4(a); int k = 0; if (k == 1) {{ {x}[i] = 4; }} return {y}[i];',UA); R(f'F_zw2_{x}{y}',f'{x}[i] = 5; if (j == 1) {{ lose({x} + i); }} return {y}[i];',UA); R(f'T_zw2_{x}{y}',f'{x}[i] = 5; if (j == 1) {{ lose({x} + i); {x}[i] = 1; }} return {y}[i];',UA)
    R(f'F_zw3_{x}{y}',f'{x}[i] = 5; if (j == 1) {{ lose({x} + i); }} if (j != 1) {{ return 0; }} return {y}[i];',UA); R(f'F_zg_{x}{y}',f'if (j == 1) goto out; {x}[i] = 5; out: return {y}[i];',UA)

# the same through a call's result, over memory the caller owns, malloc memory and a second local
def Z(n,body,res='',ens='0 <= result',proof='',al='par',**k):
    pre={'par':'','mal':'unsigned char *a = malloc(4); if (a == 0) { return 0; } '}[al]
    sg={'par':'unsigned char *a, ','mal':''}[al]; ks={'par':'uint8* a, ','mal':''}[al]; ow={'par':'owns uninitialized(a[0..4]);','mal':''}[al]
    P(n,'#include <string.h>\n#include <stdlib.h>\n'+BC+f'int f({sg}int i, int j, int n) {{ unsigned char b[4]; {pre}unsigned char *q; q = back(a, a + n, n); {body} }}\n',BK+f'int32 f({ks}int32 i, int32 j, int32 n) {{ {RQ} {res or ow} ensures {ens}; }}{proof}\n')
for al,en in (('par',''),('mal','')):
    e=(lambda x:x) if al=='par' else (lambda x:re.sub(r'return ([^;0]+);',r'{ int r = \1; free(a); return r; }',x).replace('return 0;','{ free(a); return 0; }'))
    for x,y in (('q','a'),('a','q'),('q','q')):
        t=f'{al}_{x}{y}'; z=lambda n,b,**k: Z(f'{n[0]}y{n[1:]}_{t}',e(b),al=al,**k)
        z('T_w',f'{x}[i] = 5; return {y}[i];'); z('F_n',f'return {y}[i];'); z('F_j',f'{x}[i] = 5; return {y}[j];'); z('F_lose',f'{x}[i] = 5; lose({y} + i); return {y}[i];'); z('F_lose2',f'{x}[i] = 5; lose({x} + i); return {y}[i];'); z('F_lose4',f'{x}[i] = 5; lose4({x}); return {y}[i];'); z('F_lose4b',f'{x}[i] = 5; lose4({y}); return {y}[i];')
        z('F_mc',f'memcpy({x} + i, b, 1); return {y}[i];'); z('F_mc2',f'{x}[i] = 5; memcpy({x} + i, b, 1); return {y}[i];'); z('F_mc3',f'{x}[i] = 5; memcpy({y} + i, b, 1); return {y}[i];'); z('F_mc4',f'{x}[i] = 5; memcpy({x}, b, 4); return {y}[i];'); z('F_mc5',f'b[1] = 1; {x}[i] = 5; memcpy({y} + i, b + 2, 1); return {y}[i];'); z('F_mc6',f'{x}[i] = 5; memcpy({x} + j, b, 1); return {y}[i];'); z('F_mm',f'{x}[i] = 5; memmove({x} + i, b, 1); return {y}[i];')
        z('T_mc',f'b[0] = 1; memcpy({x} + i, b, 1); return {y}[i];'); z('F_cpy',f'cpy({x} + i, b); return {y}[i];'); z('F_cpy2',f'cpy(b, {x} + i); return {y}[i];'); z('F_mcr',f'memcpy(b, {x} + i, 1); return {y}[i];'); z('F_may',f'maybe({x} + i); return {y}[i];'); z('F_may2',f'{x}[j] = 5; maybe({x} + i); return {y}[i];'); 
        z('F_if',f'if (j == 1) {{ {x}[i] = 5; }} return {y}[i];'); z('F_if2',f'{x}[i] = 5; if (j == 1) {{ lose({x} + i); }} return {y}[i];'); z('T_if2',f'{x}[i] = 5; if (j == 1) {{ lose({x} + i); {x}[i] = 1; }} return {y}[i];'); z('F_if3',f'{x}[i] = 5; if (j == 1) {{ lose({x} + i); }} if (j != 1) {{ return 0; }} return {y}[i];'); z('F_if4',f'if (j == 1) {{ {x}[i] = 5; }} else {{ memcpy({x} + i, b, 1); }} return {y}[i];')
        lp=' by { step_until(loop(0).entry); loop { invariant 0 <= k and k <= 3; decreases 3 - k; } step_until(function.exit); close(); }'
        if al=='par': z('F_lp',W%f'if (k == j) {{ {x}[i] = 5; }}'+f'return {y}[i];',proof=lp); z('F_lp2',f'int k = j; while (k < 3) {{ {x}[i] = 5; k = k + 1; }} return {y}[i];',res='owns uninitialized(a[0..4]); requires j <= 3;',proof=lp); z('F_lp3',f'{x}[i] = 5; '+W%f'if (k == j) {{ memcpy({x} + i, b, 1); }}'+f'return {y}[i];',proof=lp); z('F_lp4',W%f'if (k > 0 && k == j) {{ return {y}[i]; }}'+'return 0;',proof=lp); z('T_lp',f'{x}[i] = 5; '+W%f'{x}[i] = 6;'+f'return {y}[i];',proof=lp)
        else: z('F_re',f'{x}[i] = 5; free(a); a = malloc(4); if (a == 0) {{ return 0; }} q = back(a, a + n, n); return {y}[i];'); z('F_re2',f'{x}[i] = 5; free(a); return {y}[i];') if 0 else None
        z('F_def',f'if (n == 0) {{ {x}[i] = 5; }} int k = i; if (n != 0) {{ return {y}[k]; }} return 0;')
def run(b,c):
    n,s,k=c; d=f'{S}/p19/run/{b}'; os.makedirs(d,exist_ok=True); f=f'{d}/{n}.md'
    if 'memcpy' in s and '#include' not in s: s='#include <string.h>\n'+s
    open(f,'w').write(f'# x\n```c filename=t.c\n{s}```\n```click\nverifying "t.c";\n{k}```\n```expect\npass\n```\n')
    try: p=subprocess.run([f'{S}/bin/click-{b}','verify',f],capture_output=True,text=True,timeout=120)
    except subprocess.TimeoutExpired: return 'TIME',''
    o=re.sub(r'\s*\n\s*',' | ',p.stdout+p.stderr); return ('ok' if p.returncode==0 else 'INT' if 'internal error' in o or 'panicked' in o else 'REF'),o
if __name__=='__main__':
    bs=sys.argv[1].split(','); rx=re.compile(sys.argv[2] if len(sys.argv)>2 else ''); assert len({c[0] for c in C})==len(C),[c[0] for c in C if [x[0] for x in C].count(c[0])>1]
    cs=[c for c in C if rx.search(c[0])]
    with ThreadPoolExecutor(int(os.environ.get('J','3'))) as ex:
        for c,rs in zip(cs,ex.map(lambda c:[run(b,c) for b in bs],cs)):
            v=rs[-1][0]; m='<<< ACCEPTED' if c[0][0]=='F' and v=='ok' else '<<< lost' if c[0][0]=='T' and v!='ok' else ''
            print(c[0],*[r[0] for r in rs],m,rs[-1][1][:500],flush=True)
