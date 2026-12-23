import os
os.makedirs('/tmp/claude-0/s/559362094638/scratchpad/p3/7624d', exist_ok=True)
os.chdir('/tmp/claude-0/s/559362094638/scratchpad/p3/7624d')
H='#include <pthread.h>\n#include <stddef.h>\nstruct counter { pthread_mutex_t mu; unsigned int value; unsigned int other; };\n'
K='''target "x86_64-unknown-linux-gnu";
runtime "modeled-pthread";
verifying "p.c";
resource cs(counter: struct counter*) { field value: uint32; owns counter->value; fact counter->value == value; }
resource ot(counter: struct counter*) { owns counter->other; }
'''
L='step(pthread_mutex_lock, { access: access })'
U=lambda g,s:'step(pthread_mutex_unlock, { access: access, guard: %s, state: %s });'%(g,s)
def w(n,c,k):
    os.makedirs(n, exist_ok=True); open(n+'/p.c','w').write(H+c+'\n'); open(n+'/p.click','w').write(K+k+'\n'); open(n+'/e','w').write(n)
D='''unsigned int two(struct counter *counter) { unsigned int v; unsigned int x; pthread_mutex_lock(&counter->mu); v = counter->value; pthread_mutex_unlock(&counter->mu); pthread_mutex_lock(&counter->mu); x = counter->value; pthread_mutex_unlock(&counter->mu); return x - v; }'''
own='owns access: mutex_use(&counter->mu, cs(counter)); '
def two(n,a,b,ens='result == 0',extra=''): w(n,D,'uint32 two(struct counter* counter) { %s%s ensures %s; } by { step(); step(); let { guard: g, state: s } = %s; %s let { guard: h, state: t } = %s; %s step(); close(); }'%(own,extra,ens,L,a,L,b))
A1='with(s) { step(); } '+U('g','s'); B1='with(t) { step(); } '+U('h','t')
two('T_two',A1,B1,'result == result'); two('F_two',A1,B1); two('F_inscope','with(s) { step(); '+U('g','s')+' }',B1)
two('F_have','with(s) { step(); } have counter->value == v by { close(); } '+U('g','s'),B1)
O='''unsigned int ov(struct counter *counter) { counter->other = 3u; pthread_mutex_lock(&counter->mu); counter->value = 7u; pthread_mutex_unlock(&counter->mu); return counter->other; }'''
def ov(n,by,ens): w(n,O,'uint32 ov(struct counter* counter) { %sowns ot(counter); ensures %s; } by { %s }'%(own,ens,by))
IN='let { guard: g, state: s } = '+L+'; unfold(s); step(); let r = fold(cs(counter), { value: counter->value }); '+U('g','r')
ov('T_ov','with(ot(counter)) { step(); '+IN+' step(); }','result == 3'); ov('T_ov2','with(ot(counter)) { step(); } '+IN+' with(ot(counter)) { step(); }','result == 3'); ov('F_ov','with(ot(counter)) { step(); '+IN+' step(); }','result == 7')
P='''unsigned int pr(struct counter *counter) { unsigned int v; pthread_mutex_lock(&counter->mu); v = counter->other; pthread_mutex_unlock(&counter->mu); pthread_mutex_lock(&counter->mu); v = counter->other - v; pthread_mutex_unlock(&counter->mu); return v; }'''
def pr(n,a,b): w(n,P,'uint32 pr(struct counter* counter) { owns access: mutex_use(&counter->mu, ot(counter)); ensures result == 0; } by { step(); let { guard: g, state: s } = %s; %s let { guard: h, state: t } = %s; %s step(); close(); }'%(L,a,L,b))
pr('F_pr','with(s) { step(); } '+U('g','s'),'with(t) { step(); } '+U('h','t')); pr('F_pr2','with(ot(counter)) { step(); } '+U('g','s'),'with(ot(counter)) { step(); } '+U('h','t')); pr('F_pr3','with(s) { step(); '+U('g','s')+' }','with(t) { step(); } '+U('h','t'))

os.makedirs('../7623d', exist_ok=True); os.chdir('../7623d')
def c(n,src,k):
    os.makedirs(n, exist_ok=True); open(n+'/p.c','w').write(src+'\n'); open(n+'/p.click','w').write('verifying "p.c";\n'+k+'\n'); open(n+'/e','w').write(n)
A1='contract int32 A(int32 x) { ensures result == 1; }\n'; one='int one(int x) { return 1; }\n'; ko='int32 one(int32 x) { ensures result == 1; }\n'
g='int go(int (*f)(int), int x) { return f(x); }\n'; kg='int32 go(int32 (*f)(int32), int32 x) { requires A(f); ensures result == 1; }\n'
c('T_unrel',one+g+'int cb(int x) { return go(one, x); }\nint hold(int (*f)(int)) { return 1; }\nint top(int x) { return hold(cb); }',A1+ko+kg+'int32 cb(int32 x) { ensures result == 1; }\nint32 hold(int32 (*f)(int32)) { ensures result == 1; }\nint32 top(int32 x) { ensures result == 1; }')
c('T_sep',one+g+'int two(int x) { return 1; }\nint top(int x) { return go(one, x); }\nint top2(int x) { return go(two, x); }',A1+ko+kg+'int32 two(int32 x) { ensures result == 1; }\nint32 top(int32 x) { ensures result == 1; }\nint32 top2(int32 x) { ensures result == 1; }')
c('T_twoc',one+g+'int two(int x) { return go(one, x); }\nint run(int x) { return go(two, x); }',A1+ko+kg+'int32 two(int32 x) { ensures result == 1; }\nint32 run(int32 x) { ensures result == 1; }')
Z='contract int32 Z(int32 x) { ensures 0 == 1; }\n'; kz='int32 go(int32 (*f)(int32), int32 x) { requires Z(f); ensures 0 == 1; }\n'; kr='int32 run(int32 x) { ensures 0 == 1; }'
c('F_ret','int run(int x);\nint (*pick(void))(int) { return run; }\nint run(int x) { return pick()(x); }',Z+'int32 (*pick())(int32) { ensures result == &run; }\n'+kr)
c('F_loc','int run(int x) { int (*h)(int) = run; return h(x); }',kr)
c('F_dir','int run(int x) { return (&run)(x); }',kr)
c('F_amp',g+'int run(int x) { return go(&run, x); }',Z+kz+kr)
c('F_sinit','struct o { int (*f)(int); };\nint run(int x);\nstatic const struct o O = { run };\nint run(int x) { return O.f(x); }',kr)
c('F_garg','struct o { int (*f)(int); };\nint run(int x);\nstatic const struct o O = { run };\n'+g+'int run(int x) { return go(O.f, x); }',Z+kz+kr)
c('F_slocal',g+'struct o { int (*f)(int); };\nint run(int x) { struct o a; a.f = run; return go(a.f, x); }',Z+kz+kr)
c('F_sparam','struct o { int (*f)(int); };\nint call(struct o *a, int x) { return a->f(x); }\nint run(int x) { struct o a; a.f = run; return call(&a, x); }',Z+'int32 call(struct o* a, int32 x) { views *a; requires Z(a->f); ensures 0 == 1; }\n'+kr)
