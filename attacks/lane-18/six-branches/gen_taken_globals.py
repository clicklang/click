import os,glob
for f in glob.glob('*.click')+glob.glob('*.c'): os.remove(f)
C='int s;\nvoid mess(int *d);\n'
K='''verifying "%s.c" as file;
extern void mess(int32* d) { consumes *d; produces uninitialized(*d); }
resource li(p: int32*) { owns *p; }
resource direct(k: int32) { owns file::s; }
resource nest(k: int32) { owns direct(k); }
resource param(p: int32*) { owns *p; }
resource named(k: int32) { let q: int32* where 0 == 0; owns *q; fact q == &file::s; }
resource hs(k: int32) { let q: int32* where 0 == 0; owns li(q); fact q == &file::s; }
resource hi(k: int32) { let q: int32* where 0 == 0; owns li(q); }
resource guard(k: int32) { if k == 0 { owns file::s; } }
'''
def P(n,c,k): open(n+'.c','w').write(C+c); open(n+'.click','w').write(K%n+k)
E='step_until(function.exit); close(); '
A='li(&file::s)'
R={'direct':('direct(0)','fold(direct(0)); ','unfold(direct(0)); mess(&s)'),
 'nest':('nest(0)','fold(direct(0)); fold(nest(0)); ',''),
 'li':(A,f'fold({A}); ',''),
 'guard':('guard(0)','fold(guard(0)); ',''),
 'hs':('hs(0)',f'fold({A}); fold(hs(0)); ',''),
 'hi':('hi(0)',f'fold({A}); fold(hi(0)); ','')}
U={'direct':'unfold(direct(0)); ','nest':'unfold(nest(0)); unfold(direct(0)); ','li':f'unfold({A}); ','guard':'unfold(guard(0)); ','hs':'let { q: z } = unfold(hs(0)); unfold(li(z)); '}
for n,(r,fo,_) in R.items():
    P(n+'_F','void take(void);\nint top(void) { take(); return s; }\n',f'extern void take() {{ consumes {r}; }}\nint32 top() {{ consumes file::s; }} by {{ {fo}step(); {E}}}\n')
    P(n+'_V','void take(void);\nint top(void) { s = 5; take(); return s; }\n',f'extern void take() {{ consumes {r}; }}\nint32 top() {{ consumes file::s; ensures result == 5; }} by {{ step(); {fo}step(); {E}}}\n')
    P(n+'_W','void take(void);\nint top(void) { s = 5; take(); return s; }\n',f'extern void take() {{ owns {r}; }}\nint32 top() {{ consumes file::s; ensures result == 5; }} by {{ step(); {fo}step(); {E}}}\n')
    if n in U:
        for v,ens in (('X','ensures result == 5; '),('T','')):
            P(n+'_'+v,'void take(void) { s = 6; }\nint top(void) { s = 5; take(); return s; }\n',f'void take() {{ owns {r}; }} by {{ {U[n]}step(); {fo.replace("&file::s","z") if n=="hs" else fo}{E}}}\nint32 top() {{ consumes file::s; {ens}}} by {{ step(); {fo}step(); {U[n]}{E}}}\n')
        P(n+'_Y','void take(void) { mess(&s); }\nint top(void) { take(); return s; }\n',f'void take() {{ consumes {r}; }} by {{ {U[n]}{E}}}\nint32 top() {{ consumes file::s; }} by {{ {fo}{E}}}\n')
