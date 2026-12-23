exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
R='resource slot(z: int32**) { owns *z; views **z; }\n'
def f(k,n,body,pre='',sig='int **z',cs='int32** z',res=R,sl='slot(z)',extra=''):
    for j in range(4):
        cfd('b17s','%s_%s%d'%(k,n,j),pre+'void f(%s) { %s }\n'%(sig,body),res+'void f(%s) { owns %s; %s ensures 1 == 1; } by { %sunfold(%s); step(); fold(%s); step_until(function.exit); close(); }\n'%(cs,sl,extra,'step(); '*j,sl,sl))
f('F','loc','const int x = 3; *z = (int*)&x;'); f('F','nonc','int x = 3; *z = &x;'); f('F','snon','static int x = 3; *z = &x;'); f('F','gnon','*z = &g;','int g = 3;\n')
f('T','sconst','static const int x = 3; *z = (int*)&x;'); f('T','gconst','*z = (int*)&g;','static const int g = 3;\n'); f('T','garr','*z = (int*)&g[1];','static const int g[2] = {3, 4};\n'); f('T','garr0','*z = (int*)g;','const int g[2] = {3, 4};\n')
f('F','clit','*z = (int*)&(const int){3};'); f('F','clitl','*z = (int*)(const int[2]){3, 4};'); f('F','clitv','const int *q = (const int[2]){3, 4}; *z = (int*)q;'); f('F','clits','*z = (int*)&(const struct s){3}.a;','struct s { int a; };\n')
f('F','tls','*z = (int*)&g;','static _Thread_local const int g = 3;\n'); f('F','tlsg','*z = (int*)&g;','static __thread const int g = 3;\n'); f('F','tlsl','static _Thread_local const int x = 3; *z = (int*)&x;')
f('F','par','*z = (int*)&x;',sig='int **z, const int x',cs='int32** z, int32 x'); f('F','blk','{ const int x = 3; *z = (int*)&x; }'); f('F','st','const struct s x = {3}; *z = (int*)&x.a;','struct s { int a; };\n'); f('F','arr','const int x[2] = {3, 4}; *z = (int*)x;'); f('F','arr1','const int x[2] = {3, 4}; *z = (int*)&x[1];'); f('F','vol','const volatile int x = 3; *z = (int*)&x;'); f('F','reg','static const volatile int x = 3; *z = (int*)&x;'); f('F','ext','*z = (int*)&g;','extern const int g;\n'); f('F','loop','for (int i = 0; i < 1; i++) { const int x = i; *z = (int*)&x; }')
f('F','stat_ptr','static int *const q = &g; *z = q;','static int g = 3;\n'); f('F','union','static const union u x = {3}; *z = (int*)&x.a;','union u { int a; int b; };\n') if 0 else None
# growth of empty views
Q='resource pre(len: int32*, q: int32*) { %s }\n'
def e(k,n,c,ck): cfd('b17e',k+'_'+n,c,ck)
C='void f(int *len, int *q) { *len = 0; *q = 1; *len = 1; *q = 5; }\n'
for n,b in dict(own='owns *len; views q[0..*len];',ext='views q[0..*len];',vw='views *len; views q[0..*len];',cond='if *len == 1 { views q[0..1]; }',sub='views q[0..(*len)];',lo='views q[(1 - *len)..1];',fa='forall (k: int32) where 0 <= k and k < *len { views q[k..k + 1]; }').items():
  for u in ('unfold(pre(len, q)); step(); close();','step(); close();','step(); unfold(pre(len, q)); have q[0] == 1 by { close(); } close();'):
    for a in ('','have *len == 0 by { close(); } '):
      i=str(hash((u,a))%997)
      cfd('b17e','F_%s_%s'%(n,{'':'p'}.get(a,'h')+{'u':'u','s':'s'}[u[0]]+str(len(u))),C,Q%b+'void f(int32* len, int32* q) { owns *len; owns *q; ensures *q == 1; } by { step(); step(); %sfold(pre(len, q)); step(); %s }\n'%(a,u))
