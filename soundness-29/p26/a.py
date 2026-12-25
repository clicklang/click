import sys,os,re,subprocess
from concurrent.futures import ThreadPoolExecutor as T
S=os.environ['S']; C=[]
UN='void un(unsigned char *q) { }\n'; UK='void un(uint8* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }\n'
WR='void wr(unsigned char *q) { *q = 1; }\n'; WK='void wr(uint8* q) { consumes uninitialized(q[0..1]); produces q[0..1]; }\n'
TC='void tc(unsigned char *q) { }\n'; TK='void tc(uint8* q) { owns q[0..1]; }\n'
H=UN+WR+TC; HK=UK+WK+TK
def A(n,c,k,h=True): C.append((n,(H if h else '')+c,(HK if h else '')+k))
def F(n,body,res,proof='',sig='unsigned char *p',ks='uint8* p',en='0 == 0',ret='int',kr='int32'):
    A(n,'%s f(%s) { %s }\n'%(ret,sig,body),'%s f(%s) { %s ensures %s; }%s\n'%(kr,ks,res,en,proof))
O4='owns p[0..4]; '
ST=' by { step_until(function.exit); close(); }'
def L(inv,more=''): return ' by { step_until(loop(0).entry); loop { %s } step_until(function.exit); close(); }'%inv
I2='decreases 2 - i; invariant 0 <= i and i <= 2; '
# 1 pieces
F('F_a1','un(p + 1); return 0;',O4); F('T_a1','un(p + 1); p[1] = 3; return 0;',O4); F('T_a1b','un(p + 1); wr(p + 1); return 0;',O4)
F('F_a2','un(p + 1); tc(p); tc(p + 2); return p[1];',O4.replace('owns','consumes'))
F('F_a3','un(p + 2); tc(p); tc(p + 1); tc(p + 3); return 0;',O4); F('T_a3','tc(p + 2); tc(p); tc(p + 1); tc(p + 3); return 0;',O4)
N='unsigned char *p, int i, int j, int n'; NK='uint8* p, int32 i, int32 j, int32 n'; R='requires 0 <= i and i < n; requires 0 <= j and j < n; requires n <= 100; owns p[0..n]; '
F('F_a4','un(p + i); if (i != j) { tc(p + j); } return 0;',R,'',N,NK); F('T_a4','un(p + i); wr(p + i); tc(p + j); return 0;',R,'',N,NK)
F('F_a5','un(p + i); wr(p + j); return 0;',R+'requires i == j or i == j + 1; ','',N,NK); F('F_a6','un(p + i); p[j] = 1; return 0;',R,'',N,NK); F('T_a6','un(p + i); p[j] = 1; return 0;',R+'requires i == j; ','',N,NK)
F('F_a7','un(p + i); p[j] = 1; if (p[i] == p[i]) { return 1; } return 0;',R.replace('owns','consumes'),'',N,NK,'result == 1')
F('F_a8','un(p + i); tc(p + j); return 0;',R+'requires i != j; ','',N,NK)
RG='void ur(unsigned char *q, int a, int b) { }\n'; RK='void ur(uint8* q, int32 a, int32 b) { consumes q[a..b]; produces uninitialized(q[a..b]); }\n'
def G(n,body,res,proof='',sig=N,ks=NK,en='0 == 0'): A(n,RG+'int f(%s) { %s }\n'%(sig,body),RK+'int32 f(%s) { %s ensures %s; }%s\n'%(ks,res,en,proof))
G('F_b1','ur(p, i, j); return 0;',R+'requires i <= j; '); G('T_b1','ur(p, i, j); return 0;',R+'requires i == j; '); G('F_b2','ur(p, i, j); return 0;',R+'requires j <= i + 1; requires i <= j; ')
G('F_b3','ur(p, i, i + 1); return 0;',R); G('F_b4','ur(p, 0, n); p[0] = 1; return 0;',R); G('T_b4','ur(p, 0, n); p[0] = 1; return 0;',R+'requires n == 1; '); G('F_b5','ur(p, 1, n); p[n - 1] = 1; return 0;',R+'requires 3 <= n; '); G('T_b5','ur(p, 1, n); p[n - 1] = 1; return 0;',R+'requires 2 == n; ')
G('F_b6','ur(p, 0, 1); ur(p, 2, 3); wr(p); return 0;',R+'requires n == 4; ')
G('F_b7','ur(p + i, 0, 1); tc(p + j); return p[i];',R.replace('owns','consumes')+'requires j == i + 1; ')
# word/byte views
F('F_c1','un((unsigned char *)p + 1); return *p;','consumes p[0..1]; ','','int *p','int32* p'); F('F_c2','un((unsigned char *)p + 5); return p[0];','owns p[0..2]; ','','int *p','int32* p'); F('T_c2','un((unsigned char *)p + 5); return p[0];','consumes p[0..2]; ','','int *p','int32* p')
F('F_c3','un((unsigned char *)p + 5); p[0] = 3; return p[1];','consumes p[0..2]; ','','int *p','int32* p')
# 3 loops
SW='owns p[0..1]; owns uninitialized(q[0..1]); '
F('F_d1','int i = 0; int s = 0; while (i < 2) { unsigned char *t = p; s = *p; p = q; q = t; i = i + 1; } return s;',SW.replace('owns','consumes'),L(I2+SW),'unsigned char *p, unsigned char *q','uint8* p, uint8* q')
F('T_d1','int i = 0; int s = 0; while (i < 2) { unsigned char *t = p; s = *p; *q = 1; un(p); p = q; q = t; i = i + 1; } return s;',SW.replace('owns','consumes'),L(I2+SW),'unsigned char *p, unsigned char *q','uint8* p, uint8* q')
F('F_d2','int i = 0; while (i < 2) { un(p + i); i = i + 1; } return 0;',O4,L(I2+O4)); F('F_d2b','int i = 0; while (i < 2) { un(p + i); i = i + 1; } return p[0];','consumes p[0..4]; ',L(I2+'owns p[i..4]; '))
F('F_d3','int i = 0; while (i < 2) { if (i == 1) { un(p); i = 2; continue; } i = i + 1; } return p[0];','consumes p[0..4]; ',L(I2+O4)); F('F_d4','int i = 0; while (i < 2) { if (i == 1) { un(p); break; } i = i + 1; } return p[0];','consumes p[0..4]; ',L(I2+O4))
F('F_d5','int i = 0; while (i < 2) { un(p); if (i == 0) { p[0] = 1; } i = i + 1; } return 0;',O4,L(I2+O4)); F('T_d5','int i = 0; while (i < 2) { un(p); p[0] = 1; i = i + 1; } return 0;',O4,L(I2+O4))
F('F_d6','int i = 0; int s = 0; while (i < 2) { unsigned char a[1]; if (i == 1) { s = a[0]; } a[0] = 1; i = i + 1; } return s;','',L(I2)); F('T_d6','int i = 0; int s = 0; while (i < 2) { unsigned char a[1]; a[0] = 1; s = a[0]; i = i + 1; } return s;','',L(I2))
F('F_d7','int i = 0; unsigned char a[2]; while (i < 2) { a[i] = 1; un(a); i = i + 1; } return a[0];','',L(I2)); F('F_d8','int i = 0; unsigned char a[2]; a[0] = 1; a[1] = 1; while (i < 2) { un(a + i); i = i + 1; } return a[0];','',L(I2))
F('F_d9','int i = 0; unsigned char a[2]; a[0] = 1; while (i < 2) { un(a); if (i < 1) { a[i] = 2; } i = i + 1; } return a[0];','',L(I2+'owns a[0..1]; '))
# 2 borrow with sizes
SB='struct b { unsigned char *d; int n; };\n'
def B(n,c,k,body,res,proof='',en='0 == 0'): A(n,SB+c+'int f(struct b *b) { %s }\n'%body,k+'int32 f(struct b* b) { %s ensures %s; }%s\n'%(res,en,proof))
G1='void g(struct b *b) { b->n = 4; }\n'
B('F_e1',G1,'void g(struct b* b) { owns *b; owns b->d[0..b->n]; requires b->n == 4; }\n','un(b->d + 1); g(b); return 0;','owns *b; owns b->d[0..b->n]; requires b->n == 4; ')
B('F_e2','void g(struct b *b);\n','extern void g(struct b* b) { owns b->n; consumes b->d[0..b->n]; produces b->d[0..b->n]; views b->d; ensures b->n == 1; requires 0 <= b->n; }\n','g(b); return b->d[1];','owns b->n; views b->d; consumes b->d[0..b->n]; requires b->n == 4; ')
B('F_e3','void g(struct b *b);\n','extern void g(struct b* b) { owns b->n; views b->d; consumes b->d[0..4]; produces b->d[0..b->n]; produces uninitialized(b->d[b->n..4]); ensures 0 <= b->n and b->n <= 4; }\n','g(b); return b->d[1];','owns b->n; views b->d; consumes b->d[0..4]; ')
B('F_e4','void g(struct b *b);\n','extern void g(struct b* b) { owns b->n; views b->d; consumes b->d[0..4]; produces b->d[0..b->n]; produces uninitialized(b->d[b->n..4]); ensures 0 <= b->n and b->n <= 4; }\n','g(b); return 0;','owns b->n; views b->d; owns b->d[0..4]; ')
B('F_e5','void g(struct b *b) { if (b->n == 1) { un(b->d); } }\n','void g(struct b* b) { views *b; owns b->d[0..4]; }\n','g(b); return 0;','views *b; owns b->d[0..4]; ')
# 6 values
SS='struct s { int x; int y; };\n'
def V(n,c,k,body,res='',en='0 == 0'): A(n,SS+c+'int f(int c) { %s }\n'%body,k+'int32 f(int32 c) { %s ensures %s; }\n'%(res,en))
V('F_g1','','','struct s a; struct s b; a.x = 1; b = a; return b.y;'); V('T_g1','','','struct s a; struct s b; a.x = 1; b = a; return b.x;'); V('F_g2','','','struct s a; struct s b; b.x = 1; b.y = 2; a.x = 1; b = a; return b.y;')
V('F_g3','struct s mk(void) { struct s a; a.x = 1; return a; }\n','struct s mk() { ensures result.x == 1; }\n','struct s b = mk(); return b.y;'); V('F_g4','int gt(struct s a) { return a.y; }\n','int32 gt(struct s a) { ensures 0 == 0; }\n','struct s a; a.x = 1; return gt(a);')
V('F_g5','','','struct s a; a.x = 1; if (c) { a.y = 2; } return a.y;'); V('T_g5','','','struct s a; a.x = 1; if (c) { a.y = 2; } if (c) { return a.y; } return 0;'); V('F_g6','','','struct s a[2]; a[0].x = 1; a[0].y = 1; a[1].x = 2; a[0] = a[1]; return a[0].y;')
V('F_g7','','','int a; int b; if (c == 1) { a = 1; } b = (c == 2) ? a : 3; return b;'); V('F_g8','union u { int w; unsigned char b[4]; };\n','','union u a; a.b[0] = 1; return a.w;'); V('F_g9','union u { int w; short h; };\n','','union u a; a.w = 1; a.h = 2; union u d; d.h = a.h; return d.w;')
V('F_g10','','','int a; switch (c) { case 1: a = 1; case 2: return a; } return 0;'); V('F_g11','','','int i = 0; again: ; int a; if (i == 1) { return a; } a = 5; i = 1; goto again;')
# heap
def M(n,body,res='',proof=''): A(n,'#include <stdlib.h>\n#include <string.h>\nint f(int c) { %s }\n'%body,'int32 f(int32 c) { %s ensures 0 == 0; }%s\n'%(res,proof))
P='unsigned char *p = malloc(4); if (p == 0) { return 0; } '
M('F_h1',P+'p[0] = 1; int r = p[1]; free(p); return r;'); M('F_h2',P.replace('malloc(4)','calloc(4, 1)')+'un(p); int r = p[0]; free(p); return r;'); M('T_h2',P.replace('malloc(4)','calloc(4, 1)')+'un(p); int r = p[1]; free(p); return r;')
M('F_h3',P+'p[0] = 1; p[1] = 1; p[2] = 1; p[3] = 1; unsigned char *q = realloc(p, 8); if (q == 0) { free(p); return 0; } int r = q[4]; free(q); return r;'); M('F_h4',P+'memset(p, 0, 2); int r = p[2]; free(p); return r;'); M('F_h5',P+'unsigned char a[4]; a[0] = 1; memcpy(p, a, 4); int r = p[1]; free(p); return r;')
M('F_h6',P+'memset(p, 0, 4); unsigned char a[4]; a[0] = 1; memcpy(p, a, 4); int r = p[1]; free(p); return r;'); M('F_h7',P+'memset(p, 0, 4); un(p + 1); memmove(p, p + 1, 3); int r = p[0]; free(p); return r;'); M('F_h8',P+'memset(p, 0, 4); un(p + 1); tc(p); tc(p + 2); int r = p[1]; free(p); return r;')
M('F_h9',P+'memset(p, 0, 4); free(p); unsigned char *q = malloc(4); if (q == 0) { return 0; } int r = q[0]; free(q); return r;')
def go(c):
    n,s,k=c; open('n/%s.md'%n,'w').write('# x\n```c filename=t.c\n%s```\n```click\nverifying "t.c";\n%s```\n```expect\npass\n```\n'%(s,k))
    r=subprocess.run([S+'/bin/click-l13','verify','n/%s.md'%n],capture_output=True,text=True,timeout=300,env=dict(os.environ,RUST_MIN_STACK='8388608')); o=(r.stdout+r.stderr); l=[x.strip() for x in o.split('\n') if x.strip()]
    return n,r.returncode==0,' | '.join(l[:7])[:int(os.environ.get('W','200'))]
if __name__=='__main__':
    rx=re.compile(sys.argv[1] if len(sys.argv)>1 else '.')
    for n,ok,m in T(3).map(go,[c for c in C if rx.search(c[0])]):
        bad=(n[0]=='F')==ok; print('!!' if bad and ok else '--' if bad else '  ',n,'ok' if ok else 'REF '+m)
