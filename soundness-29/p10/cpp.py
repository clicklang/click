import subprocess,os,sys
S='/tmp/claude-0/s/559362094638/scratchpad'; D=S+'/p10/c'
C={}
def m(n,src,cl): C[n]=(src,cl)
R01='ensures 0 <= result; ensures result <= 1;'
G='struct s { int a; bool b; };\n'
X='unsigned char x[8] = {2,2,2,2,2,2,2,2}; '
MC='extern "C" void* memcpy(void*, const void*, unsigned long);\n'
FR='int32 f() { ensures result == 1; }\n'
for cn,cast in (('cc','(unsigned char*)&b'),('rc','reinterpret_cast<unsigned char*>(&b)')):
  m('F_loc_'+cn,f'int f() noexcept {{ bool b = false; unsigned char* p = {cast}; *p = 2; int r = b; return r == 0 || r == 1; }}\n',FR)
  m('F_ref_'+cn,f'int f(bool& b) noexcept {{ unsigned char* p = {cast}; *p = 2; int r = b; return r == 0 || r == 1; }}\n','int32 f(bool& b) { owns b; ensures result == 1; }\n')
  m('T_one_'+cn,f'int f(bool& b) noexcept {{ unsigned char* p = {cast}; *p = 1; int r = b; return r == 0 || r == 1; }}\n','int32 f(bool& b) { owns b; ensures result == 1; }\n')
for cn,cast in (('cc','(unsigned char*)v'),('rc','reinterpret_cast<unsigned char*>(v)')):
  m('F_fld_'+cn,G+f'int f(s* v) noexcept {{ unsigned char* p = {cast}; p[4] = 2; int r = v->b; return r == 0 || r == 1; }}\n','int32 f(s* v) { owns *v; ensures result == 1; }\n')
m('F_mc',MC+G+'int f() noexcept { '+X+'s v; memcpy(&v, x, 8); int r = v.b; return r == 0 || r == 1; }\n',FR)
m('F_mcc',MC+G+'int get(const s& v) noexcept { return v.b; }\nint f() noexcept { '+X+'s v; memcpy(&v, x, 8); return get(v); }\n','int32 get(const s& v) { views v; '+R01+' }\nint32 f() { ensures result <= 1; }\n')
m('F_bare','int f(const bool& b) noexcept { return b; }\n','int32 f(const bool& b) { '+R01+' }\n')
m('T_view','int f(const bool& b) noexcept { return b; }\n','int32 f(const bool& b) { views b; '+R01+' }\n')
m('T_fld',G+'int f(const s& v) noexcept { return v.b; }\n','int32 f(const s& v) { views v; '+R01+' }\n')
m('T_set',G+'int f(s& v, bool c) noexcept { v.b = c; return v.b; }\n','int32 f(s& v, bool c) { owns v; '+R01+' }\n')
m('T_val','int f(bool c) noexcept { return c; }\n','int32 f(bool c) { '+R01+' }\n')
m('T_cls','class K { bool on = false; int n = 0; public: bool get() const noexcept { return on; } void set(bool x) noexcept { on = x; } };\nint f(K& k) noexcept { k.set(true); return k.get(); }\n','bool K::get() const { views *this; }\nvoid K::set(bool x) { owns *this; ensures this->on == x; }\nint32 f(K& k) { owns k; ensures result <= 1; }\n')
env=dict(os.environ,RUST_MIN_STACK='8388608',CLICK_CPP_EXPORTER='/home/user/click/target/cpp-exporter/click-cpp-exporter')
for n,(src,cl) in C.items():
  fn='f'
  open(f'{D}/{n}.md','w').write(f'# x\n\n```cpp filename=cell.cpp function={fn} profile=normal_only\n{src}```\n\n```click\nverifying "cell.cpp";\n{cl}```\n\n```expect\npass\n```\n')
  out=[]
  for b in sys.argv[1:]:
    r=subprocess.run([f'{S}/bin/click-{b}','verify',n+'.md'],cwd=D,env=env,capture_output=True,text=True)
    out.append((r.returncode,' | '.join(l.strip() for l in (r.stdout+r.stderr).split('\n') if l.strip())))
  print(n,*[o[0] for o in out],'<<< BAD' if n[0]=='F' and out[-1][0]==0 else '<<< lost' if n[0]=='T' and out[-1][0] and not out[0][0] else '',out[-1][1][:330] if out[-1][0] else '')
