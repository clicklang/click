import os
R='/tmp/claude-0/s/559362094638/scratchpad/p3/7752c/'
def w(k,n,ac,acl,bc,bcl):
    d=R+k+'_'+n; os.makedirs(d,exist_ok=True)
    for f,s in (('a.c',ac),('p.c',bc),('a.click',acl),('p.click',bcl)): open(d+'/'+f,'w').write(s)
def c(n,a,b,spec='int32 k() { ensures result == 1; }',go='int go(void) { return k(); }',gs='int32 go() { ensures result == 1; }',pre=''):
    # F: b differs; T: b identical to a
    for k,bb in (('F',b),('T',a)):
        w(k,n,a+'\n','verifying "a.c";\n'+pre+spec+'\n',bb+'\n'+go+'\n','import "a.click";\nverifying "p.c";\n'+gs+'\n')
import subprocess
def x(n,a,acl,b,bcl,files={}):
    k,nn=n.split('_',1); w(k,nn,a,acl,b,bcl)
    for f,s in files.items(): open(R+n+'/'+f,'w').write(s)
VA='verifying "a.c";\n'; IM='import "a.click";\nverifying "p.c";\n'
one='int32 k() { ensures result == 1; }\n'; go1='int32 go() { ensures result == 1; }\n'; GO='int go(void) { return k(); }\n'
GO='int go(void) { return k(); }\n'
def p(n,h1,h2,body,acl,rest,bcl,pre=''):
    for k,h in (('F',h2),('T',h1)):
        x(k+'_'+n,pre+h1+body,VA+acl,pre+h+body+rest,IM+bcl)
h='static int h(void) { return %d; }\n'
C1='contract int32 One() { ensures result == 1; }\n'
FT='typedef int (*fn)(void);\n'
p('ret',h%1,h%2,'static fn k(void) { return h; }\n',C1+'int32 h() { ensures result == 1; }\nfn k() { ensures One(result); }\n','int go(void) { fn q = k(); return q(); }\n',go1,FT)
p('ret2',h%1,h%2,'static fn k(void) { return h; }\n',C1+'int32 h() { ensures result == 1; }\nint32 (*k())() { ensures One(result); }\n','int go(void) { fn q = k(); return q(); }\n',go1,FT)
p('sto',h%1,h%2,'static void k(struct o *p) { p->q = h; }\n',C1+'int32 h() { ensures result == 1; }\nvoid k(struct o* p) { owns p->q; ensures One(p->q); }\n','int go(void) { struct o v; k(&v); return v.q(); }\n',go1,FT+'struct o { fn q; };\n')
p('arg',h%1,h%2,'static int ap(fn q) { return q(); }\nstatic int k(void) { return ap(h); }\n',C1+'int32 h() { ensures result == 1; }\nint32 ap(fn q) { requires One(q); ensures result == 1; }\nint32 k() { ensures result == 1; }\n','int go(void) { return k(); }\n',go1,FT)
p('arg2',h%1,h%2,'static int ap(fn q) { return q(); }\nstatic int k(void) { return ap(&h); }\n','int32 k() { ensures result == 1; }\n','int go(void) { return k(); }\n',go1,FT)
p('tern',h%1,h%2,'static int k(int c) { fn q = c ? h : 0; if (q) return q(); return 1; }\n','int32 k(int32 c) { ensures result == 1; }\n','int go(void) { return k(1); }\n',go1,FT)
p('sinit',h%1,h%2,'static int k(void) { static fn const q = h; return q(); }\n',one,GO,go1,FT)
p('tab',h%1,h%2,'static const struct o T = { h };\nstatic int k(void) { return T.q(); }\n',one,GO,go1,FT+'struct o { fn q; };\n')
p('tabg',h%1,h%2,'const struct o T = { h };\nstatic int k(void) { return T.q(); }\n',one,GO,go1,FT+'struct o { fn q; };\n')
p('gfp',h%1,h%2,'static fn G = h;\nstatic int k(void) { return G(); }\n',C1+'int32 h() { ensures result == 1; }\nint32 k() { views G; requires One(G); ensures result == 1; }\n','int go(void) { return k(); }\n','int32 go() { views G; requires One(G); ensures result == 1; }\n',FT)
# two sources, static object
two='import "a.click";\nverifying "a.c";\nverifying "p.c";\n'
A='static int g;\nint m(void) { g = 5; return 1; }\n'
x('F_2st',A,VA+'int32 m() { owns g; ensures g == 5; ensures result == 1; }\n','int m(void);\nstatic int g;\nint go(void) { g = 0; m(); return g; }\n',two+'int32 go() { owns g; ensures result == 5; }\n')
x('T_2st',A,VA+'int32 m() { owns g; ensures g == 5; ensures result == 1; }\n','int m(void);\nint go(void) { return m(); }\n',two+'int32 go() { owns `a.c`::g; ensures result == 1; }\n')
x('T_2ext','int m(void) { return 1; }\n',VA+'int32 m() { ensures result == 1; }\n','int m(void);\nint go(void) { return m(); }\n',two+'int32 go() { ensures result == 1; }\n')
x('F_2k','static int k(void) { return 1; }\nint m(void) { return k(); }\n',VA+one+'int32 m() { ensures result == 1; }\n','int m(void);\nstatic int k(void) { return 2; }\nint go(void) { return k(); }\n',two+go1)
x('F_inl','inline int k(void) { return 1; }\nextern int k(void);\n',VA+one,'inline int k(void) { return 2; }\nint go(void) { return k(); }\n',IM+go1)
x('F_fl','static int k(void) { return 1; }\n',VA+one,'static int k(void) { return 1.9 > 1.5 ? 2 : 0; }\n'+GO,IM+go1)
