import os
R='/tmp/claude-0/s/559362094638/scratchpad/p3/7663b/'
B='''struct Shape {
    virtual int area(int scale) const noexcept = 0;
};
struct Square : Shape {
    int side;
    explicit Square(int s) noexcept : side(s) {}
    int area(int scale) const noexcept override { return scale + 1; }
};
'''
CB='''Square::Square(int s) { owns this->side; ensures this->side == s; }
int Square::area(int scale) const { ensures result == scale + 1; }
'''
SG='const Shape& same(const Shape& shape) noexcept { return shape; }\nconst Shape& gone() noexcept { Square square(3); return same(square); }\n'
SGK='const Shape& same(const Shape& shape) { ensures &result == &shape; }\nconst Shape& gone() { ensures true; }\n'
def w(n,cpp,ck,fn='caller',base=B,cb=CB):
    open(R+n+'.md','w').write('# %s\n\n```cpp filename=shapes.cpp function=%s profile=normal_only\n%s%s```\n\n```click\nimport "interfaces/cpp_virtual_method.interface.click";\nverifying "shapes.cpp";\n%s%s```\n\n```expect\npass\n```\n'%(n,fn,base,cpp,cb,ck))
K='int caller() { ensures 1 < result; }\n'

NG='const Shape& same(const Shape& shape) noexcept { return shape; }\n'; NK='const Shape& same(const Shape& shape) { ensures &result == &shape; }\n'
def g(n,body,ck=K,ex='',exk='',ng=False): w(n,(NG if ng else SG)+ex+'int caller() noexcept { %s }\n'%body,(NK if ng else SGK)+exk+ck)
U='int use(const Shape& s) noexcept { return s.area(1); }\n'; UK='int use(const Shape& s) { ensures 1 < result; }\n'
g('T_live','Square q(3); const Shape& s = same(q); return s.area(1);',ng=True); g('T_live2','Square q(3); const Shape& s = same(q); const Shape& t = s; return t.area(1);',ng=True); w('T_arg',U+'int caller() noexcept { Square q(1); return use(q); }\n',UK+K); g('T_argref','Square q(3); const Shape& s = same(q); return use(s);',ex=U,exk=UK,ng=True); g('T_two','Square q(3); const Shape& s = same(q); int a = s.area(1); int b = s.area(1); return a + b;',ck='int caller() { ensures 2 < result; }\n',ng=True)
QG='const Square& sq(const Square& s) noexcept { return s; }\nconst Square& qgone() noexcept { Square square(3); return sq(square); }\n'; QK='const Square& sq(const Square& s) { ensures &result == &s; }\nconst Square& qgone() { ensures true; }\n'
w('F_sq',QG+'int caller() noexcept { const Square& s = qgone(); return s.area(1); }\n',QK+K); w('F_squp',QG+'int caller() noexcept { const Shape& s = qgone(); return s.area(1); }\n',QK+K); w('F_sqside',QG+'int caller() noexcept { const Square& s = qgone(); return s.side; }\n',QK+'int caller() { ensures result == result; }\n')
w('F_nonconst','Square& ms(Square& s) noexcept { return s; }\nSquare& mg() noexcept { Square square(3); return ms(square); }\nint caller() noexcept { Square& s = mg(); return s.area(1); }\n','Square& ms(Square& s) { ensures &result == &s; }\nSquare& mg() { ensures true; }\n'+K)
w('F_par',NG+'int mid(const Shape& x) noexcept { const Shape& s = same(x); return s.area(1); }\nint caller() noexcept { Square q(1); return mid(q); }\n',NK+'int mid(const Shape& x) { ensures 5 < result; }\nint caller() { ensures 5 < result; }\n'); w('T_par',NG+'int mid(const Shape& x) noexcept { const Shape& s = same(x); return s.area(1); }\nint caller() noexcept { Square q(1); return mid(q); }\n',NK+'int mid(const Shape& x) { requires viewable(memory(x)); ensures 1 < result; }\n'+K); w('T_parold',NG+'int mid(const Shape& x) noexcept { const Shape& s = same(x); return s.area(1); }\nint caller() noexcept { Square q(1); return mid(q); }\n',NK+'int mid(const Shape& x) { ensures 1 < result; }\n'+K); w('T_pardir','int mid(const Shape& x) noexcept { return x.area(1); }\nint caller() noexcept { Square q(1); return mid(q); }\n','int mid(const Shape& x) { ensures 1 < result; }\n'+K)
w('F_pardead','int mid(const Shape& x) noexcept { return x.area(1); }\n'+SG+'int caller() noexcept { const Shape& s = gone(); return mid(s); }\n','int mid(const Shape& x) { ensures 1 < result; }\n'+SGK+K)
G=lambda n: '#'
R=R.replace('7663b/','7663c/')
SH='struct Shape { virtual int area(int scale) const noexcept = 0; };\n'
def p(n,classes,ck,top='Cube',call='shape.area(scale)',via='Shape',ens='scale < result'):
    w(n,'int total(const %s& shape, int scale) noexcept { return %s; }\nint caller(const %s& cube, int scale) noexcept { return total(cube, scale); }\n'%(via,call,top),ck+'int total(const %s& shape, int scale) { requires 0 <= scale and scale <= 1000; ensures %s; }\nint caller(const %s& cube, int scale) { requires 0 <= scale and scale <= 1000; ensures %s; }\n'%(via,ens,top,ens),base=SH+classes,cb='')
SO='struct Solid : Shape { int area(int scale) const noexcept override = 0; };\n'; SI='struct Solid : Shape { int area(int scale) const noexcept override { return scale + 1; } };\n'; HP='struct Half : Solid { int area(int scale) const noexcept override = 0; };\n'
c=lambda b,x='Solid':'struct Cube : %s { int area(int scale) const noexcept override { return %s; } };\n'%(x,b)
k=lambda e,n='Cube':'int %s::area(int scale) const { requires 0 <= scale and scale <= 1000; ensures result == %s; }\n'%(n,e)
p('T_ok',SO+c('scale + 1'),k('scale + 1')); p('F_bad',SO+c('scale'),k('scale')); p('F_nock',SO+c('scale'),''); p('F_lie',SO+c('scale'),k('scale + 1')); p('F_mid',SI+HP+c('scale','Half'),k('scale')+k('scale + 1','Solid')); p('F_midnock',SI+HP+c('scale','Half'),k('scale + 1','Solid')); p('T_mid',SI+HP+c('scale + 1','Half'),k('scale + 1')+k('scale + 1','Solid')); p('F_viaS',SO+c('scale'),k('scale'),via='Solid'); p('F_viaSnock',SO+c('scale'),'',via='Solid'); p('F_noover',SO+'struct Cube : Solid { int area(int scale) const noexcept { return scale; } };\n',''); p('F_hide',SO+'struct Cube : Solid { int area(int scale) const noexcept override { return scale + 1; } int area(long scale) const noexcept { return 0; } };\n',k('scale + 1'),call='shape.area(scale)',ens='result == 0'); p('F_final',SO+c('scale').replace('override','final'),''); p('F_grand',SO+c('scale + 1')+'struct Big : Cube { int area(int scale) const noexcept override { return scale; } };\n',k('scale + 1'),top='Big'); p('F_grandk',SO+c('scale + 1')+'struct Big : Cube { int area(int scale) const noexcept override { return scale; } };\n',k('scale + 1')+k('scale','Big'),top='Big'); p('F_req',SO+c('scale + 1'),k('scale + 1').replace('<= 1000','<= 10')); p('F_two','struct Solid : Shape { int area(int scale) const noexcept override = 0; };\nstruct Other : Solid { int area(int scale) const noexcept override { return scale; } };\n'+c('scale + 1'),k('scale + 1'),top='Other')
