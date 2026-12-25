import a; from a import *; C=a.C; C.clear()
RC='struct rc { char c; int x; };\nvoid cp(struct rc *d, const struct rc *s) { memcpy(d, s, sizeof(*d)); }\nvoid t8(unsigned char *q) { }\nvoid t4(unsigned char *q) { }\n'
RK='void cp(struct rc* d, const struct rc* s) { owns *d; views *s; }\nvoid t8(uint8* q) { owns q[0..8]; }\nvoid t4(uint8* q) { owns q[0..4]; }\n'
def Z(n,body,res='owns o[0..8]; ',proof='',en='0 == 0'): A(n,'#include <string.h>\n'+RC+'int f(unsigned char *o, struct rc *d, const struct rc *s, int n) { %s }\n'%body,RK+'int32 f(uint8* o, struct rc* d, const struct rc* s, int32 n) { %s views *s; requires o == (d as (uint8*)); requires aligned(d, 4); requires 0 <= n; ensures %s; }%s\n'%(res,en,proof),h=True)
CO='consumes o[0..8]; '
Z('F_a1','t8(o); cp(d, s); return o[1];',CO); Z('F_a2','cp(d, s); t8(o); return 0;',CO); Z('F_a3','cp(d, s); return 0;'); Z('F_a4','cp(d, s); t4(o + 4); return o[2];',CO); Z('F_a5','cp(d, s); t4(o); return 0;',CO); Z('T_a5','cp(d, s); t4(o + 4); return 0;',CO); Z('T_a0','t8(o); return o[1];',CO)
Z('F_a6','cp(d, s); un(o + 5); o[5] = 1; return o[3];',CO); Z('F_a7','*d = *s; return o[1];',CO); Z('F_a8','*d = *s; return 0;'); Z('F_a9','d->c = 1; d->x = 1; *d = *s; t8(o); return 0;',CO)
Z('F_a10','cp(d, s); o[1] = 1; o[2] = 1; return 0;'); Z('T_a10','cp(d, s); o[1] = 1; o[2] = 1; o[3] = 1; return 0;')
Z('F_a11','int i = 0; while (i < 2) { t8(o); cp(d, s); i = i + 1; } return 0;',CO,L(I2)); Z('F_a12','int i = 0; while (i < 2) { cp(d, s); i = i + 1; } return o[1];',CO,L(I2+'owns *d; views *s; ')); Z('F_a13','int i = 0; while (i < 2) { cp(d, s); o[1] = 1; o[2] = 1; i = i + 1; } return 0;','owns o[0..8]; ',L(I2+'owns o[0..8]; views *s; ')); Z('T_a13','int i = 0; while (i < 2) { cp(d, s); o[1] = 1; o[2] = 1; o[3] = 1; i = i + 1; } return 0;','owns o[0..8]; ',L(I2+'owns o[0..8]; views *s; '))
# unions, bit-fields, bool
def U(n,ty,body,res,c='',k='',proof='',ks='struct t* p',en='0 == 0'): A(n,ty+c+'int f(struct t *p) { %s }\n'%body,k+'int32 f(%s) { %s ensures %s; }%s\n'%(ks,res,en,proof))
TU='struct t { int k; union { unsigned char c; int i; } u; };\n'
U('F_u1',TU,'p->k = 1; p->u.c = 1; return p->u.i;','consumes uninitialized(*p); '); U('F_u2',TU,'p->k = 1; p->u.c = 1; return 0;','consumes uninitialized(*p); produces *p; '); U('T_u2',TU,'p->k = 1; p->u.i = 1; return 0;','consumes uninitialized(*p); produces *p; ')
U('F_u3',TU,'g(p); return p->u.i;','consumes *p; ','void g(struct t *p) { p->u.c = 1; }\n','void g(struct t* p) { consumes uninitialized(*p); produces p->k; produces p->u; }\n'); U('F_u4',TU,'p->u.c = 1; return p->u.i;','consumes p->k; consumes uninitialized(p->u); ')
U('F_u5',TU,'struct t a; a.k = 1; a.u.c = 1; *p = a; return p->u.i;','consumes uninitialized(*p); ')
BF='struct t { unsigned int a : 3; unsigned int b : 5; unsigned int c : 24; };\n'
U('F_b1',BF,'p->a = 1; return p->b;','consumes uninitialized(*p); '); U('F_b2',BF,'p->a = 1; return 0;','consumes uninitialized(*p); produces *p; '); U('F_b3',BF,'struct t x; x.a = 1; return x.b;',''); U('T_b1',BF,'p->a = 1; return p->a;','consumes uninitialized(*p); ')
LD='struct t { long double d; };\n'
U('F_l1',LD,'p->d = 1; return 0;','consumes uninitialized(*p); produces *p; ')
AR='struct t { int n; int a[3]; };\n'
U('F_r1',AR,'p->n = 1; p->a[0] = 1; p->a[2] = 1; return 0;','consumes uninitialized(*p); produces *p; '); U('T_r1',AR,'p->n = 1; p->a[0] = 1; p->a[1] = 1; p->a[2] = 1; return 0;','consumes uninitialized(*p); produces *p; ')
U('F_r2',AR,'int i = 1; p->n = 1; while (i < 3) { p->a[i] = 1; i = i + 1; } return p->a[0];','consumes uninitialized(*p); ',proof=L('decreases 3 - i; invariant 1 <= i and i <= 3; '))
U('F_r3',AR,'g(p->a); return p->a[1];','consumes *p; ','void g(int *q) { }\n','void g(int32* q) { consumes q[1..2]; produces uninitialized(q[1..2]); }\n'); U('F_r4',AR,'g(p->a); return 0;','owns *p; ','void g(int *q) { }\n','void g(int32* q) { consumes q[1..2]; produces uninitialized(q[1..2]); }\n'); U('F_r5',AR,'g(p->a); h(p); return 0;','consumes *p; ','void g(int *q) { }\nvoid h(struct t *p) { }\n','void g(int32* q) { consumes q[1..2]; produces uninitialized(q[1..2]); }\nvoid h(struct t* p) { owns *p; }\n')
# nested loops, partial ownership
F('F_n1','int i = 0; while (i < 2) { int j = 0; while (j < 2) { un(p + j); j = j + 1; } p[0] = 1; i = i + 1; } return 0;',O4,L(I2+O4))
R2='uint8* p, int32 n'; Q2='unsigned char *p, int n'; NN='requires 2 <= n; requires n <= 100; '
def LL(o,inn,post='',m='step_until(loop.back_edge); close();'): return ' by { step_until(loop(0).entry); loop { decreases n - i; invariant 0 <= i and i <= n; %s maintain by { %s } } step_until(function.exit); close(); }'%(o,m)
F('F_n2','int i = 0; while (i < n) { un(p + i); i = i + 1; } return p[0];','consumes p[0..n]; '+NN,LL('owns p[0..n]; ',''),Q2,R2); F('F_n3','int i = 0; while (i < n) { p[i] = 1; un(p + i); i = i + 1; } return 0;','owns p[0..n]; '+NN,LL('owns p[0..n]; ',''),Q2,R2); F('T_n3','int i = 0; while (i < n) { un(p + i); p[i] = 1; i = i + 1; } return 0;','owns p[0..n]; '+NN,LL('owns p[0..n]; ',''),Q2,R2); F('T_n3b','int i = 0; while (i < n) { tc(p + i); i = i + 1; } return 0;','owns p[0..n]; '+NN,LL('owns p[0..n]; ',''),Q2,R2)
F('F_n4','int i = 0; while (i < n) { un(p + i); if (i + 1 < n) { p[i + 1] = 1; } i = i + 1; } return 0;','owns p[0..n]; '+NN,LL('owns p[0..n]; ','').replace('maintain by { step_until(loop.back_edge); close(); }',''),Q2,R2)
F('F_n5','int i = 0; while (i < n) { un(p); p[i] = 1; i = i + 1; } return 0;','owns p[0..n]; '+NN,LL('owns p[0..n]; ',''),Q2,R2)
F('F_n6','int i = 0; un(p); while (i < n) { tc(p + 1); i = i + 1; } return p[0];','consumes p[0..n]; '+NN,LL('owns p[1..2]; ',''),Q2,R2); F('F_n7','int i = 0; while (i < n) { if (i == 0) { un(p); } else { tc(p + 1); } i = i + 1; } return p[0];','consumes p[0..n]; '+NN,LL('owns p[0..n]; ','').replace('maintain by { step_until(loop.back_edge); close(); }',''),Q2,R2)
F('F_n8','int i = 0; while (i < n) { if (i == 3) { un(p); return p[0]; } i = i + 1; } return 0;','consumes p[0..n]; '+NN,LL('owns p[0..n]; ','').replace('maintain by { step_until(loop.back_edge); close(); }',''),Q2,R2)
F('F_n9','unsigned char *q = p + n; un(q - 1); return 0;','owns p[0..n]; '+NN,'',Q2,R2); F('F_n10','unsigned char *q = p + n; un(q - 1); tc(p); wr(p + 0); return p[n - 1];','consumes p[0..n]; '+NN,'',Q2,R2)
if __name__=='__main__':
    rx=re.compile(sys.argv[1] if len(sys.argv)>1 else '.')
    for n,ok,m in T(3).map(go,[c for c in C if rx.search(c[0])]):
        bad=(n[0]=='F')==ok; print('!!' if bad and ok else '--' if bad else '  ',n,'ok' if ok else 'REF '+m)
