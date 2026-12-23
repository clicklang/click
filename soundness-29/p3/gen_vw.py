exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='b16v'
S='resource slot(z: int32**) { owns *z; views **z; }\nresource pair(p: int32*, q: int32*) { owns *p; views *q; }\nresource zs(q: int32*) { owns *q; fact *q == 0; }\nresource pz(p: int32*, q: int32*) { owns *p; views zs(q); }\nresource pf(p: int32*, q: int32*) { owns *p; views *q; fact *q == 0; }\n'
def z(n,k,c,cl,s=S): cfd(O,k+'_'+n,'#include <stdlib.h>\n'+c,s+cl)
RD='int rd(int *p, int *q) { return *q; }\n'
RZ='int32 rd(int32* p, int32* q) { consumes pz(p, q); ensures result == 0; } by { unfold(pz(p, q)); observe(zs(q)); step_until(function.exit); close(); }\n'
RF='int32 rd(int32* p, int32* q) { consumes pf(p, q); ensures result == 0; } by { unfold(pf(p, q)); step_until(function.exit); close(); }\n'
U='int use(int *p, int *q) { *p = 0; *q = 0; *q = 7; return rd(p, q); }\n'
E=' step(); step_until(function.exit); close(); }\n'
H='int32 use(int32* p, int32* q) { consumes *p; owns *q; ensures result == 0; }'
z('pz','F',RD+U,RZ+H+' by { step(); step(); fold(zs(q)); fold(pz(p, q)); unfold(zs(q));'+E)
z('pf','F',RD+U,RF+H+' by { step(); step(); fold(pf(p, q));'+E)
z('pf_obs','F',RD+U,RF+H+' by { step(); step(); fold(zs(q)); observe(zs(q)); fold(pf(p, q)); unfold(zs(q));'+E)
z('pz_own2','F',RD+U,S.replace('pz(','pzz(').split('\n')[3].replace('views zs(q)','views pf2(q)')+'\nresource pf2(q: int32*) { views zs(q); }\n'.replace('views zs(q);','views zs(q);')+RZ.replace('pz(','pzz(').replace('observe(zs(q))','observe(pf2(q)); observe(zs(q))')+H+' by { step(); step(); fold(zs(q)); fold(pf2(q)); fold(pzz(p, q)); unfold(zs(q));'+E)
# borrow through a call: view stored by callee
MK='void mk(int **z, int *q) { *z = q; }\n'
for v,req in (('views','views *q;'),('owns','owns *q;'),('cons','consumes *q;')):
    M='void mk(int32** z, int32* q) { consumes *z; %s produces slot(z); ensures *z == q; } by { step(); fold(slot(z)); step_until(function.exit); close(); }\n'%req
    z('mk_'+v,'F',MK,M)
    z('mkx_'+v,'F',MK+'int run(int **z, int *y) { mk(z, y); free(y); return **z; }\n',M+'int32 run(int32** z, int32* y) { consumes *z; consumes *y; consumes allocation(y, 4); } by { step(); step(); unfold(slot(z)); step(); close(); }\n')
    M2='extern '+M.split(' by {')[0]+'\n'
    if v=='views':
        z('ex_free','F','void mk(int **z, int *q);\nint run(int **z, int *y) { mk(z, y); free(y); return **z; }\n',M2+'int32 run(int32** z, int32* y) { consumes *z; consumes *y; consumes allocation(y, 4); } by { step(); step(); unfold(slot(z)); step(); close(); }\n')
        for nm,by in (('a',' by { step(); unfold(slot(z)); step(); fold(slot(z)); step(); step_until(function.exit); close(); }'),('b',' by { step(); unfold(slot(z)); fold(slot(z)); step(); unfold(slot(z)); step_until(function.exit); close(); }'),('c',' by { step(); unfold(slot(z)); step(); step_until(function.exit); close(); }')):
            z('ex_wr_'+nm,'F','void mk(int **z, int *q);\nint run(int **z, int *y) { *y = 5; mk(z, y); *y = 7; return **z; }\n',M2+'int32 run(int32** z, int32* y) { consumes *z; consumes *y; ensures result == 5; }'+by.replace('{ step();','{ step(); step();',1)+'\n')
# views stored then slot returned; produce
z('ret','F',MK.replace('mk','f'),'void f(int32** z, int32* q) { consumes *z; views *q; produces slot(z); }')
z('auto_pair','F',RD+U,RZ+H+' by { step(); step(); fold(zs(q));'+' step();'+E)
z('auto_none','F',RD+U,RF+H)
for nm,cal in (('auto_own','owns pair(p, q);'),('auto_cons','consumes pair(p, q);')):
    z(nm,'F','void g(int *p, int *q);\nint f(int *p, int *q) { g(p, q); *q = 1; return 0; }\n','extern void g(int32* p, int32* q) { %s ensures 1 == 1; }\nint32 f(int32* p, int32* q) { owns *p; owns *q; ensures result == 0; }\n'%cal)
# static / const
z('ro_local','F','int *g;\nvoid f(int **z) { const int x = 3; *z = (int *)&x; }\n','void f(int32** z) { owns slot(z); } by { step(); step(); unfold(slot(z)); step(); fold(slot(z)); step_until(function.exit); close(); }\n')
z('ro_local2','F','void f(int **z) { const int x = 3; *z = (int *)&x; }\n','void f(int32** z) { consumes *z; produces slot(z); } by { step(); step(); fold(slot(z)); step_until(function.exit); close(); }\n')
z('ro_static','T','static const int x = 3;\nvoid f(const int **z) { *z = &x; }\n','resource cs(z: const int32**) { owns *z; views **z; }\nvoid f(const int32** z) { consumes *z; views x; produces cs(z); } by { step(); fold(cs(z)); step_until(function.exit); close(); }\n')
z('st_nonconst','F','static int x = 3;\nint f(int *p) { x = 0; x = 7; return rd(p, &x); }\n'.replace('static int x = 3;\n','static int x = 3;\n'+RD),RF+'int32 f(int32* p) { consumes *p; owns x; ensures result == 0; } by { step(); fold(pf(p, &x)); step(); step_until(function.exit); close(); }\n')
z('ro_lit','T','int f(const char **z) { *z = "ab"; return 0; }\n','resource cs(z: const char**) { owns *z; views (*z)[0..3]; }\nint32 f(const char** z) { consumes *z; produces cs(z); ensures result == 0; } by { step(); fold(cs(z)); step_until(function.exit); close(); }\n')
z('ro_ptr','F','int y = 0;\nstatic int *const tab = &y;\nint f(int *p) { return 0; }\n','resource t2(p: int32*) { owns *p; views *tab; }\nint32 f(int32* p) { consumes *p; owns y; produces t2(p); ensures result == 0; } by { fold(t2(p)); step_until(function.exit); close(); }\n')
# frozen composites, bounds
z('bound','F','int f(int *p, int *q) { *q = 0; *q = 1; p[0] = 5; return p[0]; }\n','resource bd(p: int32*, q: int32*) { views *q; owns p[0..*q]; }\nint32 f(int32* p, int32* q) { owns *q; ensures result == 5; } by { step(); fold(bd(p, q)); step(); unfold(bd(p, q)); step(); step(); close(); }\n')
z('bound2','F','int f(int *p, int *q) { *q = 0; *q = 1; p[0] = 5; return p[0]; }\n','resource cq(q: int32*) { owns *q; }\nresource bd(p: int32*, q: int32*) { views *q; owns p[0..*q]; }\nint32 f(int32* p, int32* q) { owns *q; ensures result == 5; } by { step(); fold(cq(q)); observe(cq(q)); fold(bd(p, q)); unfold(cq(q)); step(); unfold(bd(p, q)); step(); step(); close(); }\n')
z('iter','F','int f(int *p, int *q) { *q = 0; *q = 1; p[0] = 5; return p[0]; }\n','resource bd(p: int32*, q: int32*) { views *q; forall (k: int32) where 0 <= k and k < *q { owns p[k..k + 1]; } }\nint32 f(int32* p, int32* q) { owns *q; ensures result == 5; } by { step(); fold(bd(p, q)); step(); unfold(bd(p, q)); step(); step(); close(); }\n')
# guard
z('gv','F',RD+U,'resource pg(p: int32*, q: int32*) { owns *p; if p != 0 { views *q; } fact *p == 0; }\nint32 rd(int32* p, int32* q) { consumes pg(p, q); requires p != 0; ensures result == 0; } by { unfold(pg(p, q)); step_until(function.exit); close(); }\n'+'int32 use(int32* p, int32* q) { consumes *p; owns *q; requires p != 0; ensures result == 0; } by { step(); step(); fold(pg(p, q));'+E)
