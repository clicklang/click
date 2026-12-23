import os,json,subprocess
import re
B='/tmp/claude-0/s/559362094638/scratchpad/p3/7630c/'
AR='["-ffreestanding", "-nostdinc", "-nostdinc++"]'
def w(n,shape,helpers,body,extra='',spec='',sq='int area(int scale) const noexcept override { return 7; }',more=''):
    src='''%sstruct Shape {
    int* log;
    explicit Shape(int& out) noexcept : log(&out) {}
    virtual ~Shape() noexcept { %s }
    %s
    virtual int area(int scale) const noexcept = 0;
};
struct Square : Shape {
    explicit Square(int& out) noexcept : Shape(out) {}
    ~Square() noexcept override {}
    %s
};
%sint caller(int& out) noexcept { Square sq(out); return 0; }
'''%(extra,body,helpers,sq,more)
    d=B+n; os.makedirs(d,exist_ok=True); open(d+'/a.cpp','w').write(src)
    open(d+'/m.cpp','w').write(src+'int main(){ int o=1; caller(o); return 0; }\n')
    r=subprocess.run(['/usr/lib/llvm-19/bin/clang++','-std=c++20','-w','-o',d+'/x',d+'/m.cpp'],capture_output=True,text=True)
    if r.returncode: print('CLANG',n,r.stderr[:200])
    else:
        o=subprocess.run([d+'/x'],capture_output=True,text=True); ab=o.returncode!=0
        if ab!=(n[0]=='F'): print('LABEL',n,o.returncode)
    for f in ('/x','/m.cpp'):
        if os.path.exists(d+f): os.replace(d+f,B+'last'+f[1:].replace('.','_'))
    open(d+'/click.project.json','w').write('{"units": {"a": {"language": "c++", "args": %s, "sources": {"a.cpp": {"functions": ["caller"], "dependencies": []}}}}}'%AR)
    os.makedirs(d+'/interfaces',exist_ok=True); open(d+'/interfaces/s.interface.click','w').write('int Shape::area(int scale) const { ensures 0 < result; }\n'); open(d+'/p.click','w').write('import "interfaces/s.interface.click";\nverifying "a.cpp";\n'+spec+'''
Shape::Shape(int32& out) { owns this->log; ensures this->log == &out; }
Shape::~Shape() { owns this->log; owns this->log[0..1]; ensures this->log == old(this->log); }
Square::Square(int32& out) { owns this->base.log; ensures this->base.log == &out; }
Square::~Square() { owns this->base.log; owns this->base.log[0..1]; ensures this->base.log == old(this->base.log); }
int caller(int32& out) { owns out; ensures result == 0; }
''')
H='int helper() const noexcept { return area(3); }'; HS='int Shape::helper() const { ensures 0 < result; }\n'; G='int got = helper(); *log = got;'
w('F_base','',H,G,spec=HS); w('F_h2','',H+' int h2() const noexcept { return helper(); }','int got = h2(); *log = got;',spec=HS+'int Shape::h2() const { ensures 0 < result; }\n'); w('F_thisq','',H,'int got = this->helper(); *log = got;',spec=HS); w('F_par','',H,'int got = (*this).helper(); *log = got;',spec=HS); w('F_dir','','','int got = area(3); *log = got;')
w('F_virt','','virtual int kind() const noexcept { return area(3); }','int got = kind(); *log = got;',spec='int Shape::kind() const { ensures 0 < result; }\n'); w('F_cond','',H,'int got = 1; if (*log > 0) { got = helper(); } *log = got;',spec=HS); w('F_arg','',H+' int add(int k) const noexcept { return k; }','int got = add(helper()); *log = got;',spec=HS+'int Shape::add(int k) const { ensures result == k; }\n')
FR='struct Shape;\nint ask(const Shape& s) noexcept;\n'; FRD='int ask(const Shape& s) noexcept { return s.area(3); }\n'
w('F_free','','','int got = ask(*this); *log = got;',extra=FR,more=FRD,spec='int ask(const Shape& s) { ensures 0 < result; }\n'); w('F_ref','','','const Shape& s = *this; int got = s.area(3); *log = got;'); w('F_ptr','','','const Shape* s = this; int got = s->area(3); *log = got;'); w('F_free2','','int help() const noexcept { return ask(*this); }','int got = help(); *log = got;',extra=FR,more=FRD,spec='int ask(const Shape& s) { ensures 0 < result; }\nint Shape::help() const { ensures 0 < result; }\n')
w('F_tmpl','','template<class T> int ht(T k) const noexcept { return area(k); }','int got = ht<int>(3); *log = got;',spec='int Shape::ht<int>(int k) const { ensures 0 < result; }\n'); w('F_recur','','int a(int k) const noexcept { if (k <= 0) { return area(3); } return a(k - 1); }','int got = a(2); *log = got;',spec='int Shape::a(int k) const { decreases k; requires 0 <= k; ensures 0 < result; }\n')
w('F_loop','',H,'int i = 0; int got = 1; while (i < 1) { got = helper(); i = i + 1; } *log = got;',spec=HS); w('F_tern','',H,'int got = *log > 0 ? helper() : 1; *log = got;',spec=HS); w('F_ret','',H,'if (helper() > 0) { return; } *log = 1;',spec=HS)
# a destructor of a member / base reached
w('F_member','','Guard g{*this};','*log = 1;',extra='struct Shape; struct Guard { const Shape& s; explicit Guard(const Shape& x) noexcept : s(x) {} ~Guard() noexcept; };\n',more='Guard::~Guard() noexcept { int k = s.area(3); }\n') 
w('F_ctor','',H,'*log = 1;',spec=HS) if 0 else None
w('T_noh','',H,'*log = 1;',); w('T_conc','','int seven() const noexcept { return 7; }','int got = seven(); *log = got;',spec='int Shape::seven() const { ensures result == 7; }\n'); w('T_virt','','virtual int kind() const noexcept { return 4; }','int got = kind(); *log = got;',spec='int Shape::kind() const { ensures 0 < result; }\n'); w('T_fld','','int cnt = 0;','*log = *log;'); w('T_empty','',H,''); w('T_qual','',H,'int got = 5; *log = got;')
w('T_mid','','int a() const noexcept { return b(); } int b() const noexcept { return 4; }','int got = a(); *log = got;',spec='int Shape::a() const { ensures 0 < result; }\nint Shape::b() const { ensures 0 < result; }\n')
w('T_argfld','','int a(int k) const noexcept { return k; }','int got = a(*log); *log = got;',spec='int Shape::a(int k) const { ensures result == k; }\n')
w('T_freev','','','int got = same(*log); *log = got;',extra='int same(int k) noexcept { return k; }\n',spec='int same(int k) { ensures result == k; }\n')
