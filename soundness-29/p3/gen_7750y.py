import os,json
B='/tmp/claude-0/s/559362094638/scratchpad/p3/7750y/'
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

def o(k,n,con,fc,mem='int on(T *q) noexcept { return 1; }',use='return c.on(p);',h='int on(T* q)'): r(k,n,mem,use,(h,con+' ensures result == 1;'),fc)
o('F','max','views *q; ensures address(q) <= 18446744073709551608u64;','address(p) <= 18446744073709551608u64')
o('F','al','views *q; ensures aligned(q, 8);','aligned(p, 8)')
o('F','fields','views *this; ensures address(&this->b) == address(&this->a) + 8u64;','result == 1')
o('F','fields2','views *this; ensures address(&this->a) + 8u64 == address(&this->b); ensures address(&this->a) + 8u64 != address(&this->b);','result == 2')
o('F','idx','ensures address(&q[1]) == address(q) + 8u64;','address(p + 1) == address(p) + 8u64')
o('F','neg','ensures address(q - 1) == address(q) - 8u64;','address(p - 1) == address(p) - 8u64')
o('F','diff','ensures (q + 1) - q == 1; ensures address(q + 1) - address(q) == 8u64;','address(p + 1) - address(p) == 8u64')
o('F','rng','views q[0..2]; ensures address(q) <= 18446744073709551599u64;','result == 2')
o('F','bytes','views *q; ensures viewable((q as (uint8*))[0..8]);','viewable((p as (uint8*))[0..8])')
o('F','fun','ensures nx(q);','address(p + 1) == address(p) + 8u64')
o('F','size','views *q; ensures sizeof(T) == 8;','sizeof(int) == 8')
o('F','cast','ensures address((q as (int*)) + 2) == address(q + 1);','address(p + 2) == address(p + 1)')
o('T','cast2','ensures address((q as (int*)) + 1) == address(q) + 4u64;','address(p + 1) == address(p) + 4u64')
o('F','rec','ensures address(this + 1) == address(this) + 16u64;','result == 2')
o('F','sep','views q[0..1]; views *this; ensures 1 == 1;','result == 2')
o('T','two','views *q; ensures *q == old(*q);','result == 1')
