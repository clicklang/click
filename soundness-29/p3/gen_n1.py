exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7684c'
RZ='if result != 0 { allocates(result, 4); produces result[0..1]; }'
RN='if n > 0 { allocates(result, 4); produces result[0..1]; }'
OA={'pos':'if n > 0 { produces allocation(o, 4); }','un':'produces allocation(o, 4);','neg':'if n <= 0 { produces allocation(o, 4); }','m':'if m > 0 { produces allocation(o, 4); }','ref':'if n > 0 { produces allocation(o, 4); } if m > 0 { produces allocation(o, 4); }'}
C={}
for a,x in OA.items():
    C['zz_'+a]=(x+' '+RZ,0); C['zr_'+a]=(RZ+' '+x,0); C['nn_'+a]=(x+' '+RN,1); C['nr_'+a]=(RN+' '+x,1)
C['two1']=('if n > 0 { allocates(result, 4); } if m > 0 { produces result[0..1]; }',1)
C['zplus']=('if n > 0 { produces allocation(result, 4); produces result[0..1]; } if m > 0 { allocates(result, 4); }',1)
C['imp']=('produces allocation(o, 4); '+RZ+' ensures n > 0 implies result != 0;',1)
C['m0']=('produces allocation(o, 4); if m > 0 { allocates(result, 4); produces result[0..1]; }',0)
C['m0r']=('if m > 0 { allocates(result, 4); produces result[0..1]; } if n > 0 { produces allocation(o, 4); }',0)
for k,(c,nn) in C.items():
  for test,cc in {'null':'if (r == 0) { return 1; }','same':'if (r == o) { return 1; }'}.items():
    for fr in ('free(r); ',''):
        b='#include <stdlib.h>\nint use(int *(*f)(int, int, int *), int *o) { int *r = f(1, 0, o); %s %sreturn 0; }\n'%(cc,fr)
        for own in ('owns allocation(o, 4);','consumes allocation(o, 4);'):
            cfd(O,'%s_%s_%s%s%s'%('T' if nn else 'F',k,test,'_f' if fr else '','_c' if own[0]=='c' else ''),b,'contract int32* Alloc(int32 n, int32 m, int32* o) { consumes allocation(o, 4); %s }\nint32 use(int32* (*f)(int32, int32, int32*), int32* o) { requires Alloc(f); %s ensures result == 0; }\n'%(c,own))
O='7686'
def u(n,d,b,g,bad,ck='owns g;',by='',x='',sig='void',ks=''):
    for l,v in (('T',g),('F',bad)):
        if v is not None: cfd(O,'%s_%s'%(l,n),d+'int f(%s) { %s }\n'%(sig,b),x+'int32 f(%s) { %s ensures %s; }%s\n'%(ks,ck,'result == %s'%v if not isinstance(v,str) else v,by))
G='int g;\nvoid seti(int n) { g = n; }\nint geti(void) { return g; }\nvoid setp(int *p, int n) { *p = n; }\n'
X='void seti(int32 n) { owns g; ensures g == n; }\nint32 geti() { views g; ensures result == g; }\nvoid setp(int32* p, int32 n) { owns *p; ensures *p == n; }\n'
def s(n,b,g,bad,**k): u(n,G,b,g,bad,x=X,**k)
s('call','int g = 7; seti(3); return g;',7,3); s('call2','int g = 7; seti(3); g = 4; return geti();',3,4); s('callg','int g = 7; seti(3); return geti();',3,7)
s('ptr','int *q = &g; int g = 7; *q = 3; return g;',7,3); s('ptr2','int *q = &g; int g = 7; *q = 3; g = 5; return *q;',3,5); s('ptrg','int *q = &g; int g = 7; *q = 3; g = 5; return geti();',3,5); s('setp','int *q = &g; int g = 7; setp(q, 3); return g;',7,3); s('setl','int g = 7; setp(&g, 3); return g;',3,7); s('setl2','seti(9); int g = 7; setp(&g, 3); return geti();',9,3)
s('post','seti(1); { int g = 7; seti(3); } return g;',3,1); s('postb','seti(1); { int g = 7; seti(3); g = 6; } return g;',3,6); s('postn','seti(1); { int g = 7; g = 6; } return g;',1,6); s('ext','int g = 7; { extern int g; g = 3; } return g;',7,3); s('extg','int g = 7; { extern int g; g = 3; } return geti();',3,7); s('ext2','int g = 7; { extern int g; seti(3); return g; }',3,7); s('ext3','int g = 7; int r; { extern int g; g = 3; r = g; } return r + g;',10,14)
s('par','seti(3); return g;',None,3,sig='int g',ks='int32 g',ck='owns g;') ; s('nest','int g = 7; { int g = 8; seti(3); g = 9; } return g;',7,9); s('nest3','int g = 7; { int g = 8; seti(3); g = 9; } return geti();',3,9)
s('loop','int g = 7; int i = 0; while (i < 2) { seti(i); i = i + 1; } return g;',7,1,by=' by { step_until(loop(0).entry); loop { decreases 2 - i; invariant 0 <= i and i <= 2; invariant g == 7; } step_until(function.exit); close(); }'); s('loopin','int i = 0; seti(1); while (i < 2) { int g = 7; g = 8; i = i + 1; } return g;',1,8,by=' by { step_until(loop(0).entry); loop { decreases 2 - i; invariant 0 <= i and i <= 2; invariant g == 1; } step_until(function.exit); close(); }'); s('forl','seti(1); for (int g = 0; g < 2; g++) { seti(5); } return g;',5,2,by=' by { step_until(loop(0).entry); loop { decreases 2 - g; invariant 0 <= g and g <= 2; } step_until(function.exit); close(); }')
s('if','seti(1); if (n) { int g = 7; seti(3); g = 4; } return g;','n == 0 or result == 3','n == 0 or result == 4',sig='int n',ks='int32 n')
s('stat','static int g = 7; g = 7; seti(3); return g;',7,3) ; s('stat2','static int g = 7; g = 8; seti(3); return geti();',3,8)
s('own','int g = 7; seti(3); return 0;','g == 3','g == 7'); s('own2','int g = 7; seti(3); g = 8; return 0;','g == 3','g == 8')
s('addr','int *q = &g; int g = 7; if (q == &g) { return 1; } return 0;',0,1)
A='int g[2];\nvoid seta(int n) { g[0] = n; }\nint geta(void) { return g[0]; }\n'; XA='void seta(int32 n) { owns g[0..2]; ensures g[0] == n; }\nint32 geta() { views g[0..2]; ensures result == g[0]; }\n'
def a(n,b,g,bad,**k): u(n,A,b,g,bad,x=XA,ck='owns g[0..2];',**k)
a('a1','int g[2]; g[0] = 7; seta(3); return g[0];',7,3); a('a2','int g[2]; g[0] = 7; seta(3); g[0] = 5; return geta();',3,5); a('a3','int g = 7; seta(3); return g;',7,3); a('a4','int *q = g; int g[2]; g[0] = 7; q[0] = 3; return g[0];',7,3); a('a5','int *q = g; int g[2]; g[0] = 7; q[0] = 3; g[0] = 6; return q[0];',3,6); a('a6','int *g = 0; seta(3); if (g == 0) { return 1; } return 0;',1,0)
T='struct s { int a; int b; };\nstruct s g;\nvoid sets(int n) { g.a = n; }\nint gets_(void) { return g.a; }\n'; XT='void sets(int32 n) { owns g; ensures g.a == n; ensures g.b == old(g.b); }\nint32 gets_() { views g; ensures result == g.a; }\n'
def st(n,b,g,bad,**k): u(n,T,b,g,bad,x=XT,**k)
st('s1','struct s g; g.a = 7; g.b = 1; sets(3); return g.a;',7,3); st('s2','struct s g; g.a = 7; g.b = 1; sets(3); g.a = 5; return gets_();',3,5); st('s3','struct s *q = &g; struct s g; g.a = 7; g.b = 1; q->a = 3; return g.a;',7,3); st('s4','struct s *q = &g; struct s g; g.a = 7; g.b = 1; *q = g; g.a = 9; return gets_();',7,9); st('s5','struct s *q = &g; struct s g; g.a = 7; g.b = 1; q->a = 3; g = *q; return g.a;',3,7); st('s6','int g = 7; sets(3); return g;',7,3)
P='int k; int m;\nint *g;\nvoid setq(int *n) { g = n; }\n'; XP='void setq(int32* n) { owns g; ensures g == n; }\n'
u('p1',P,'int *g = &k; setq(&m); if (g == &k) { return 1; } return 0;',1,0,x=XP); u('p2',P,'int *g = &k; setq(&m); *g = 5; return k;',5,0,x=XP,ck='owns g; owns k; owns m; requires k == 0; requires m == 0;'); u('p3',P,'int *g = &k; setq(&m); *g = 5; return m;',0,5,x=XP,ck='owns g; owns k; owns m; requires k == 0; requires m == 0;')
