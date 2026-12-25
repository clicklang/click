import a; from a import *; C=a.C; C.clear()
RS='''resource Cell(p: uint8*) { owns p[0..1]; }
resource Raw(p: uint8*) { owns uninitialized(p[0..1]); }
resource On(p: uint8*, k: int32) { if k == 1 { owns p[0..1]; } }
resource Off(p: uint8*, k: int32) { if k != 1 { owns uninitialized(p[0..1]); } }
resource Two(p: uint8*) { owns Cell(p); owns Cell(p + 1); }
'''
def D(n,body,res,proof,sig='unsigned char *p',ks='uint8* p',en='0 == 0',c='',k=''): A(n,c+'int f(%s) { %s }\n'%(sig,body),RS+k+'int32 f(%s) { %s ensures %s; } by { %s }\n'%(ks,res,en,proof))
E='step_until(function.exit); close();'
def Lp(inv,pre='',body='',post=''): return 'step_until(loop(0).entry); %s loop { %s maintain by { %s } } %s step_until(function.exit); %s close();'%(pre,inv,body,post,'')
PQ='unsigned char *p, unsigned char *q'; PK='uint8* p, uint8* q'
# swap through folded resources
sw='int i = 0; int s = 0; while (i < 2) { unsigned char *t = p; s = *p; %s p = q; q = t; i = i + 1; } return s;'
D('F_r1',sw%'','consumes Cell(p); consumes Raw(q); ',Lp(I2+'owns Cell(p); owns Raw(q); ','','unfold(Cell(p)); unfold(Raw(q)); step(); step(); step(); step(); step(); fold(Cell(p)); fold(Raw(q)); step_until(loop.back_edge); close();'),PQ,PK)
D('T_r1',sw%'*q = 1;','consumes Cell(p); consumes Raw(q); ',Lp(I2+'owns Cell(p); owns Raw(q); ','','unfold(Cell(p)); unfold(Raw(q)); step(); step(); step(); step(); step(); step(); fold(Cell(p)); fold(Raw(q)); step_until(loop.back_edge); close();'),PQ,PK)
# plain fold refusals
D('F_r2','un(p); return 0;','owns Cell(p); ','unfold(Cell(p)); step(); fold(Cell(p)); step(); close();'); D('T_r2','un(p); wr(p); return 0;','owns Cell(p); ','unfold(Cell(p)); step(); step(); fold(Cell(p)); step(); close();')
D('F_r3','un(p + 1); return 0;','owns Two(p); ','unfold(Two(p)); unfold(Cell(p + 1)); step(); fold(Cell(p + 1)); fold(Two(p)); step(); close();')
D('F_r4','un(p + 1); tc(p); return 0;','owns Two(p); ','unfold(Two(p)); unfold(Cell(p)); unfold(Cell(p + 1)); step(); step(); fold(Cell(p)); fold(Cell(p + 1)); fold(Two(p)); step(); close();')
# flag index
D('F_f1','un(p); int k = 1; return 0;','consumes On(p, k); consumes Off(p, k); requires k == 1; produces On(p, 1); produces Off(p, 1); ','unfold(On(p, k)); unfold(Off(p, k)); step(); fold(On(p, 1)); fold(Off(p, 1)); step(); step(); close();','unsigned char *p, int k','uint8* p, int32 k')
D('F_f2','return p[0];','consumes On(p, k); consumes Off(p, k); ','unfold(On(p, k)); unfold(Off(p, k)); step(); close();','unsigned char *p, int k','uint8* p, int32 k'); D('T_f2','return p[0];','consumes On(p, k); consumes Off(p, k); requires k == 1; ','unfold(On(p, k)); unfold(Off(p, k)); step(); close();','unsigned char *p, int k','uint8* p, int32 k')
D('F_f3','k = 1; return p[0];','consumes On(p, k); consumes Off(p, k); ','step(); unfold(On(p, k)); unfold(Off(p, k)); step(); close();','unsigned char *p, int k','uint8* p, int32 k'); D('F_f4','k = 1; return p[0];','consumes On(p, k); consumes Off(p, k); requires k == 0; ','unfold(On(p, k)); unfold(Off(p, k)); step(); fold(On(p, k)); fold(Off(p, k)); unfold(On(p, 1)); unfold(Off(p, 1)); step(); close();','unsigned char *p, int k','uint8* p, int32 k')
D('F_f5','int i = 0; int s = 0; while (i < 2) { s = i; i = i + 1; } return s;','owns On(p, 0); owns Off(p, 0); produces On(p, 2); produces Off(p, 2); '.replace('owns','consumes'),Lp(I2+'owns On(p, i); owns Off(p, i); ','','unfold(On(p, i)); unfold(Off(p, i)); step(); step(); fold(On(p, i)); fold(Off(p, i)); close();'))
D('F_f6','int i = 0; int s = 0; while (i < 2) { if (i == 1) { s = p[0]; } i = i + 1; } return s;','consumes On(p, 0); consumes Off(p, 0); ',Lp(I2+'owns On(p, i); owns Off(p, i); ','','unfold(On(p, i)); unfold(Off(p, i)); if i == 1 { step(); step(); step(); fold(On(p, i)); fold(Off(p, i)); close(); } else { step(); step(); fold(On(p, i)); fold(Off(p, i)); close(); }'))
D('T_f6','int i = 0; int s = 0; while (i < 2) { if (i == 1) { s = p[0]; } p[0] = 1; i = i + 1; } return s;','consumes On(p, 0); consumes Off(p, 0); ',Lp(I2+'owns On(p, i); owns Off(p, i); ','','unfold(On(p, i)); unfold(Off(p, i)); if i == 1 { step(); step(); step(); step(); fold(On(p, i)); fold(Off(p, i)); close(); } else { step(); step(); step(); fold(On(p, i)); fold(Off(p, i)); close(); }'))
# growing buffer
BU='struct b { unsigned char *d; int n; int cap; };\n'; BR='resource Buf(b: struct b*) { owns *b; owns b->d[0..b->n]; owns uninitialized(b->d[b->n..b->cap]); fact 0 <= b->n; fact b->n <= b->cap; fact b->cap <= 100; }\n'
def Bf(n,body,proof,res='owns Buf(b); requires b->n < b->cap; ',c='',k='',en='0 == 0'): D(n,body,res,proof,'struct b *b','struct b* b',en,BU+c,BR+k)
Bf('F_u1','b->n = b->n + 1; return 0;','unfold(Buf(b)); step(); fold(Buf(b)); step(); close();','consumes Buf(b); produces Buf(b); requires b->n < b->cap; views *b; '.replace('views *b; ',''))
Bf('T_u1','b->d[b->n] = 7; b->n = b->n + 1; return 0;','unfold(Buf(b)); step(); step(); fold(Buf(b)); step(); close();')
Bf('F_u2','b->n = b->cap; return 0;','unfold(Buf(b)); step(); fold(Buf(b)); step(); close();','owns Buf(b); ')
Bf('F_u3','b->d[b->n + 1] = 7; b->n = b->n + 2; return 0;','unfold(Buf(b)); step(); step(); fold(Buf(b)); step(); close();','owns Buf(b); requires b->n + 1 < b->cap; ')
Bf('F_u4','int m = b->n; b->d[m] = 7; un(b->d + m); b->n = m + 1; return 0;','unfold(Buf(b)); step(); step(); step(); step(); step(); fold(Buf(b)); step(); close();')
Bf('F_u5','int m = b->n; b->d[m] = 7; un(b->d); b->n = m + 1; return 0;','unfold(Buf(b)); step(); step(); step(); step(); step(); fold(Buf(b)); step(); close();')
Bf('T_u5','int m = b->n; b->d[m] = 7; tc(b->d); b->n = m + 1; return 0;','unfold(Buf(b)); step(); step(); step(); step(); step(); fold(Buf(b)); step(); close();')
Bf('F_u6','b->d = b->d + 0; un(b->d); return 0;','unfold(Buf(b)); step(); step(); fold(Buf(b)); step(); close();','owns Buf(b); requires 1 <= b->n; ')
Bf('F_u7','int i = 0; while (i < 2) { b->n = b->n + 1; i = i + 1; } return 0;',Lp(I2+'owns Buf(b); invariant b->n == i; ','','unfold(Buf(b)); step(); step(); fold(Buf(b)); close();'),'owns Buf(b); requires b->n == 0; requires b->cap == 4; ')
Bf('T_u7','int i = 0; while (i < 2) { b->d[b->n] = 1; b->n = b->n + 1; i = i + 1; } return 0;',Lp(I2+'owns Buf(b); invariant b->n == i; ','','unfold(Buf(b)); step(); step(); step(); fold(Buf(b)); close();'),'owns Buf(b); requires b->n == 0; requires b->cap == 4; ')
# sized pieces, ordered
N3='requires 0 <= i and i < j and j < n; requires n <= 100; owns p[0..n]; '
for q in ('F','T'):
    w='' if q=='F' else 'p[i] = 1; '
    F(q+'_p1','un(p + i); tc(p + j); %sreturn 0;'%w,N3,'',N,NK); F(q+'_p2','tc(p + j); un(p + i); %sreturn 0;'%w,N3,'',N,NK); F(q+'_p3','un(p + j); tc(p + i); %sreturn 0;'%w.replace('i','j'),N3,'',N,NK); F(q+'_p4','un(p + i); un(p + j); p[j] = 1; %sreturn 0;'%w,N3,'',N,NK)
F('F_p5','un(p + i); p[i + 1] = 1; return 0;',N3,'',N,NK); F('F_p6','un(p + i); int k = i + 1; p[k] = 1; tc(p + k); return 0;',N3,'',N,NK)
# word elements with void* unwriting
VU='#include <string.h>\nvoid uw(void *q);\n'; VK='extern void uw(void* q) { consumes q[0..1]; produces uninitialized(q[0..1]); }\n'
# guards
def GQ(n,ck,ki,body,res,proof=''): A(n,ck+'int f(unsigned char *p, int *g) { %s }\n'%body,ki+'int32 f(uint8* p, int32* g) { %s ensures 0 == 0; }%s\n'%(res,proof))
GQ('F_q1','void gg(unsigned char *p, int *g);\n','extern void gg(uint8* p, int32* g) { owns *g; requires *g == 1; consumes p[0..1]; if *g == 1 { produces p[0..1]; } if *g != 1 { produces uninitialized(p[0..1]); } }\n','gg(p, g); return 0;','owns *g; requires *g == 1; owns p[0..1]; ')
GQ('F_q2','void gg(unsigned char *p, int *g) { un(p); *g = 0; }\n','void gg(uint8* p, int32* g) { owns *g; requires *g == 1; if *g == 1 { consumes p[0..1]; } if *g == 1 { produces p[0..1]; } if *g != 1 { produces uninitialized(p[0..1]); } }\n','gg(p, g); return 0;','owns *g; requires *g == 1; owns p[0..1]; ')
GQ('F_q3','void gg(unsigned char *p, int *g) { un(p); *g = 0; }\n','void gg(uint8* p, int32* g) { owns *g; requires *g == 1; consumes p[0..1]; if *g == 1 { produces p[0..1]; } if *g != 1 { produces uninitialized(p[0..1]); } }\n','gg(p, g); return 0;','owns *g; requires *g == 1; owns p[0..1]; ')
GQ('T_q3','void gg(unsigned char *p, int *g) { un(p); *g = 0; }\n','void gg(uint8* p, int32* g) { owns *g; requires *g == 1; consumes p[0..1]; if *g == 1 { produces p[0..1]; } if *g != 1 { produces uninitialized(p[0..1]); } ensures *g == 0; }\n','gg(p, g); wr(p); return 0;','owns *g; requires *g == 1; owns p[0..1]; ')
if __name__=='__main__':
    rx=re.compile(sys.argv[1] if len(sys.argv)>1 else '.')
    for n,ok,m in T(3).map(go,[c for c in C if rx.search(c[0])]):
        bad=(n[0]=='F')==ok; print('!!' if bad and ok else '--' if bad else '  ',n,'ok' if ok else 'REF '+m)
