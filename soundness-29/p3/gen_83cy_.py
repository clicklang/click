import re
B='/tmp/claude-0/s/559362094638/scratchpad/p3/83cy/'
R='resource slot(z: Z*) { owns z->q; views z->q[0..1]; }\nresource pair(p: int32*, q: int32*) { owns *p; views *q; }\nresource cell1(q: int32*) { owns *q; }\nresource czz(z: CZ*) { owns z->q; views z->q[0..1]; }\n'
def w(n,k,cpp,click,fn='f',tail='pass',hdr=''):
    R='\n'.join(l for l in globals()['R'].split('\n') if not ('slot(z: Z' in l and not re.search(r'(?<!C)Z\b',cpp)) and not ('CZ' in l and 'CZ' not in cpp))
    open(B+'%s_%s.md'%(k,n),'w').write('# t\n\n```cpp filename=o.cpp function=%s profile=normal_only\nstruct Z { int* q; };\nstruct CZ { const int* q; };\n%s\n```\n\n```click\nverifying "o.cpp";\n%s%s\n```\n\n```expect\npass\n```\n'%(fn,cpp,R,click))
def put(n,k,cpp,cl='owns slot(z);',i=1,pre='',sl='slot',args='Z* z',cargs='Z* z',ret='void',rs='',steps=None):
    for j in range(0,3):
        w('%s_%d'%(n,j),k,pre+'%s f(%s) noexcept { %s }'%(ret,args,cpp),'%s f(%s) { %s ensures 1 == 1; } by { %sunfold(%s(z)); step(); fold(%s(z)); step_until(function.exit); close(); }'%(ret,cargs,cl,'step(); '*j,sl,sl))
put('n','F','int x = 3; z->q = &x;'); put('c','F','const int x = 3; z->q = const_cast<int*>(&x);'); put('cex','F','constexpr int x = 3; z->q = const_cast<int*>(&x);'); put('cs','F','const int x = 3; z->q = (int*)&x;')
put('sc','T','static const int x = 3; z->q = const_cast<int*>(&x);'); put('ca','F','const int x[2] = {3, 4}; z->q = const_cast<int*>(x);')
for nm,b in (('k_n','int x = 3; z->q = &x;'),('k_c','const int x = 3; z->q = &x;'),('k_cex','constexpr int x = 3; z->q = &x;'),('k_tmp','const int& x = 3; z->q = &x;'),('k_tmp2','const int& x = 1 + 2; z->q = &x;'),('k_arr','const int x[2] = {3, 4}; z->q = x;'),('k_arr2','const int x[2] = {3, 4}; z->q = &x[1];'),('k_new','const int* x = new const int(3); z->q = x; delete x;'),('k_blk','{ const int x = 3; z->q = &x; }')):
    put(nm,'F',b,cl='owns czz(z);',sl='czz',args='CZ* z',cargs='CZ* z')
put('k_st','T','static const int x = 3; z->q = &x;',cl='owns czz(z);',sl='czz',args='CZ* z',cargs='CZ* z'); put('k_stcex','T','static constexpr int x = 3; z->q = &x;',cl='owns czz(z);',sl='czz',args='CZ* z',cargs='CZ* z'); put('k_g','T','z->q = &G;',pre='constexpr int G = 3;\n',cl='owns czz(z);',sl='czz',args='CZ* z',cargs='CZ* z'); put('k_gm','F','z->q = &G.m;',pre='struct M { mutable int m; };\nconst M G{3};\nvoid wr() noexcept { G.m = 7; }\n',cl='owns czz(z);',sl='czz',args='CZ* z',cargs='CZ* z')
put('par','F','z->q = &x;',cl='owns czz(z);',sl='czz',args='CZ* z, const int x',cargs='CZ* z, int x')
# owner stores into slot by reference
G='int get(int* p, int* q) noexcept { return *q; }\n'
GC='int get(int* p, int* q) { consumes pair(p, q); ensures result == old(*q); } by { unfold(pair(p, q)); step_until(function.exit); close(); }\n'
w('own','F',G+'int f(int* p, int* q) noexcept { *p = 0; *q = 0; *q = 7; return get(p, q); }',GC+'int f(int* p, int* q) { consumes *p; owns *q; ensures result == 0; } by { step(); step(); fold(pair(p, q)); step(); step_until(function.exit); close(); }')
w('ref','F',G+'int f(int& p, int& q) noexcept { p = 0; q = 0; q = 7; return get(&p, &q); }',GC+'int f(int32& p, int32& q) { consumes p; owns q; } by { step(); step(); fold(pair(&p, &q)); step(); step_until(function.exit); close(); }')
w('obs','F',G+'int f(int* p, int* q) noexcept { *p = 0; *q = 0; *q = 7; return get(p, q); }',GC+'int f(int* p, int* q) { consumes *p; owns *q; } by { step(); step(); fold(cell1(q)); observe(cell1(q)); fold(pair(p, q)); unfold(cell1(q)); step(); step_until(function.exit); close(); }')
w('dtor','F','struct K { Z* z; int v; explicit K(Z* s) noexcept : z(s), v(3) {} ~K() noexcept { z->q = &v; } };\nint f(Z* z) noexcept { K k(z); return 1; }','K::K(Z* s) { owns this->z; owns this->v; ensures this->z == s; ensures this->v == 3; }\nK::~K() { owns this->z; owns this->v; owns slot(this->z); ensures 1 == 1; } by { unfold(slot(this->z)); step(); fold(slot(this->z)); step_until(function.exit); close(); }\nint f(Z* z) { owns slot(z); ensures result == 1; }')
w('del','F','int f(Z* z) noexcept { int* x = new int(3); z->q = x; delete x; return *z->q; }','int f(Z* z) { owns slot(z); } by { step(); unfold(slot(z)); step(); fold(slot(z)); step(); unfold(slot(z)); step_until(function.exit); fold(slot(z)); close(); }')
w('viewok','T','int g(Z* z) noexcept { return *z->q; }\nint f(int* q) noexcept { Z s{q}; return *s.q; }','int f(int* q) { views *q; ensures result == *q; } by { step(); fold(slot(&s)); unfold(slot(&s)); step_until(function.exit); close(); }')
