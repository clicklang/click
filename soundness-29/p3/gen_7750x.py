import os,json
B='/tmp/claude-0/s/559362094638/scratchpad/p3/7750x/'
def p(k,n,src,cl,main='int main(){int a[2]={1,2}; return f(a);}'):
    d=B+k+'_'+n; os.makedirs(d,exist_ok=True)
    open(d+'/a.cpp','w').write(src); open(d+'/m_.cxx','w').write('int f(int*p) noexcept;\n'+main+'\n')
    open(d+'/p.click','w').write('verifying "a.cpp";\n'+cl)
    json.dump({"units":{"a":{"language":"c++","args":["-ffreestanding"],"sources":{"a.cpp":{"functions":["f"],"templates":["C<T>"]}}}}},open(d+'/click.project.json','w'))
M='template <class T> struct C { T a; T b; %s };\n'
def q(k,n,mem,use,cl): p(k,n,M%mem+'int f(int *p) noexcept { C<int> c{1, 2}; %s }\n'%use,cl)
F='int f(int* p) { ensures result == %s; }\n'

def r(k,n,mem,use,con,fc,ret='int'):
    hd=con[0]; nm=hd.split('(')[0].rsplit(' ',1)
    q(k,n,mem,use,'template<class T> %s C<T>::%s(%s { %s }\n'%(nm[0],nm[1],hd.split('(',1)[1],con[1])+'int f(int* p) { ensures %s; }\n'%fc)
A8='address(p + 1) == address(p) + 8u64'
r('F','cadr','int on(T *q) noexcept { return 1; }','return c.on(p);',('int on(T* q)','ensures result == 1; ensures address(q + 1) == address(q) + 8u64;'),A8)
r('F','cadr2','T *nx(T *q) noexcept { return q; }','int *z = c.nx(p); return 1;',('T* nx(T* q)','ensures result == q; ensures address(q + 1) == address(q) + 8u64;'),A8)
r('F','code','T *nx(T *q) noexcept { return q + 1; }','int *z = c.nx(p); return 1;',('T* nx(T* q)','views q[0..2]; ensures result == q + 1; ensures address(result) == address(q) + 8u64;'),A8)
r('F','code2','int nx(T *q) noexcept { return q + 1 == q; }','return c.nx(p);',('int nx(T* q)','views q[0..2]; ensures result == 0;'),'result == 1')
r('F','fld','int on() noexcept { return 1; }','return c.on();',('int on()','views *this; ensures result == 1; ensures address(&this->b) == address(&this->a) + 8u64; ensures 1 == 2;'),'1 == 2')
r('F','fld2','int on() noexcept { return 1; }','return c.on();',('int on()','views *this; ensures result == 1; ensures address(&this->b) == address(&this->a) + 8u64;'),'result == 2')
r('F','sz','int sz() noexcept { return sizeof(T); }','return c.sz();',('int sz()','views *this; ensures result == 8;'),'result == 8')
r('F','sz2','int sz() noexcept { return sizeof(C); }','return c.sz();',('int sz()','views *this; ensures result == 16;'),'result == 16')
r('F','own','int st(T v) noexcept { a = v; return 1; }','return c.st(3);',('int st(T v)','owns *this; ensures result == 1; ensures aligned(&this->a, 8);'),'result == 2')
r('T','val','int on(T *q) noexcept { return 1; }','return c.on(p);',('int on(T* q)','views *this; ensures result == 1;'),'result == 1')
r('T','set','int st(T v) noexcept { b = v; return 1; }','c.st(7); return c.a;',('int st(T v)','owns *this; ensures this->b == v; ensures this->a == old(this->a);'),'result == 1')
r('T','get','T get() noexcept { return a; }','return c.get();',('T get()','views *this; ensures result == this->a;'),'result == 1')
