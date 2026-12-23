exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_vw.py').read().split("RD='int rd")[0].replace("O='b16v'","O='b16b'"))
CU='resource cur(c: int32**, n: int32) { owns *c; views (*c)[0..n]; }\nresource cur0(c: int32**) { owns *c; views (*c)[0..4]; fact (*c)[0] == 1; }\nresource two(c: int32**, d: int32**) { owns *c; owns *d; views **c; views **d; }\n'
MK='void mk(int **c, int *a) { *c = a; }\n'; MKC='void mk(int32** c, int32* a) { consumes *c; views a[0..4] as s; produces cur(c, 4) from s; ensures *c == a; } by { step(); fold(cur(c, 4)); step_until(function.exit); close(); }\n'
def b(n,k,body,proof,res,own='owns a[0..4];',extra='',xk=''):
    z(n,k,MK+extra+'int sum(int *a) { int *c = 0; %s }\n'%body,CU+MKC+xk+'int32 sum(int32* a) { %s ensures %s; } by { %s close(); }\n'%(own,res,proof))
b('t1','T','a[0] = 1; mk(&c, a); return *c;','step(); step(); step(); step(); unfold(cur(&c, 4)); step();','result == 1')
b('t2','T','a[0] = 1; mk(&c, a); int r = *c; a[0] = 2; return r;','step(); step(); step(); step(); unfold(cur(&c, 4)); step(); step(); step(); step();','result == 1')
for i,ops in enumerate(['unfold(cur(&c, 4)); step(); fold(cur(&c, 4)); unfold(cur(&c, 4)); step();','unfold(cur(&c, 4)); fold(cur(&c, 4)); step(); unfold(cur(&c, 4)); step();','unfold(cur(&c, 4)); step(); step();','step(); step();','unfold(cur(&c, 4)); step(); fold(cur0(&c)); unfold(cur0(&c)); step();','unfold(cur(&c, 4)); fold(cur0(&c)); step(); unfold(cur0(&c)); step();','unfold(cur(&c, 4)); fold(cur0(&c)); unfold(cur0(&c)); step(); fold(cur0(&c)); unfold(cur0(&c)); step();']):
  for j in (3,4):
    b('w%d%d'%(i,j),'F','a[0] = 1; mk(&c, a); a[0] = 2; return *c;','step(); '*j+ops,'result == 1')
    b('x%d%d'%(i,j),'T','a[0] = 1; mk(&c, a); a[0] = 2; return *c;','step(); '*j+ops,'result == 2') if i<4 else None
    b('f%d%d'%(i,j),'F','mk(&c, a); free(a); return *c;','step(); '*(j-1)+ops,'1 == 1',own='consumes a[0..4]; consumes allocation(a, 16);')
# end of borrow through a consumer
DR='void drop(int **c) { }\n'; DRC='void drop(int32** c) { consumes cur(c, 4); } by { step_until(function.exit); close(); }\n'
b('d1','T','a[0] = 1; mk(&c, a); drop(&c); a[0] = 2; return a[0];','step(); step(); step(); step(); step(); step(); step();','result == 2',extra=DR,xk=DRC)
b('d2','F','a[0] = 1; mk(&c, a); drop(&c); a[0] = 2; return a[0];','step(); step(); step(); step(); step(); step(); step();','result == 1',extra=DR,xk=DRC)
# keep view past drop
b('d3','F','int *e = 0; a[0] = 1; mk(&c, a); e = c; c = 0; a[0] = 2; return *e;','step(); step(); step(); step(); step(); unfold(cur(&c, 4)); step(); fold(slot(&e)); step(); step(); unfold(slot(&e)); step();','result == 1')
b('d3t','T','int *e = 0; a[0] = 1; mk(&c, a); e = c; return *e;','step(); step(); step(); step(); step(); unfold(cur(&c, 4)); step(); fold(slot(&e)); unfold(slot(&e)); step();','result == 1')
# with
W='resource zs2(q: int32*) { owns *q; }\nresource bd(p: int32*, q: int32*) { views *q; owns p[0..*q]; }\n'
z('wi1','F','int f(int **z, int *y) { *z = y; *y = 7; free(y); return **z; }\n','int32 f(int32** z, int32* y) { owns slot(z); consumes *y; consumes allocation(y, 4); } by { with(slot(z)) { step(); } step(); step(); unfold(slot(z)); step(); fold(slot(z)); close(); }\n')
z('wi2','F','int f(int **z, int *y) { *z = y; *y = 7; free(y); return **z; }\n','int32 f(int32** z, int32* y) { owns slot(z); consumes *y; consumes allocation(y, 4); } by { fold(zs2(y)); observe(zs2(y)); with(slot(z)) { step(); } unfold(zs2(y)); step(); step(); unfold(slot(z)); step(); fold(slot(z)); close(); }\n'.replace('int32 f','resource zs2(q: int32*) { owns *q; }\nint32 f',1))
LP='int f(int **z, int *y) { int i = 0; while (i < 1) { *z = y; i = i + 1; } free(y); return **z; }\n'
for i,(cl,mb) in enumerate([('owns slot(z); views *y;','with(slot(z)) { step(); } step(); close();'),('owns slot(z); owns *y;','with(slot(z)) { step(); } step(); close();'),('owns slot(z); owns *y;','unfold(slot(z)); step(); fold(slot(z)); step(); close();'),('owns slot(z);','unfold(slot(z)); step(); fold(slot(z)); step(); close();')]):
    z('lp%d'%i,'F',LP,'int32 f(int32** z, int32* y) { owns slot(z); consumes *y; consumes allocation(y, 4); } by { step(); step(); loop { %s invariant 0 <= i and i <= 1; decreases 1 - i; maintain by { %s } } step(); unfold(slot(z)); step(); fold(slot(z)); close(); }\n'%(cl,mb))
# empty view then widen; subrange
z('wid','F','int f(int **z, int *y) { *z = y; *y = 7; return **z; }\n','resource sl(z: int32**, n: int32) { owns *z; views (*z)[0..n]; }\nint32 f(int32** z, int32* y) { owns sl(z, 0); owns *y; } by { unfold(sl(z, 0)); step(); step(); fold(sl(z, 0)); step(); close(); }\n')
z('swp','T','void f(int **a, int **b) { int *t = *a; *a = *b; *b = t; }\n','void f(int32** a, int32** b) { owns slot(a); owns slot(b); } by { unfold(slot(a)); unfold(slot(b)); step(); step(); step(); step(); fold(slot(a)); fold(slot(b)); step_until(function.exit); close(); }\n')
z('swpy','F','void f(int **a, int *y) { *a = y; }\n','void f(int32** a, int32* y) { owns slot(a); owns *y; } by { unfold(slot(a)); step(); fold(slot(a)); step_until(function.exit); close(); }\n')
z('swpq','F','void f(int **a, int *y) { *a = y; }\n','void f(int32** a, int32* y) { owns slot(a); owns *y; requires *a == y; } by { unfold(slot(a)); step(); fold(slot(a)); step_until(function.exit); close(); }\n') if 0 else None
