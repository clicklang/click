import subprocess,os,sys
S='/tmp/claude-0/s/559362094638/scratchpad'; D=S+'/p7/cpp2'; os.makedirs(D,exist_ok=True)
A='''template<class T> class Two {
public:
    unsigned char a = 0;
    T x;
    T y;
    unsigned char b = 0;
    void sx(T v) noexcept { x = v; }
    void sb(unsigned char v) noexcept { b = v; }
    void sy(T v) noexcept { y = v; }
};
void use(Two<int>& c, Two<unsigned char>& d, int x, unsigned char y) noexcept { c.sx(x); d.sx(y); c.sy(x); c.sb(y); }
'''
def md(n,m,ty,body):
  open(f'{D}/{n}.md','w').write(f'# x\n\n```cpp filename=cell.cpp function=use profile=normal_only templates=Two<T>\n{A}```\n\n```click\nverifying "cell.cpp";\ntemplate<class T> void Two<T>::{m}({ty} v) {{ {body} }}\n```\n\n```expect\npass\n```\n')
U='unsigned char'
md('T_own_x','sx','T','owns this->x; ensures this->x == v;')
md('F_own_x_sy','sy','T','owns this->x;')
md('F_own_x_sb','sb',U,'owns this->x;')
md('F_own_y_sb','sb',U,'owns this->y;')
md('F_own_a_sb','sb',U,'owns this->a;')
md('T_own_b_sb','sb',U,'owns this->b; ensures this->b == v;')
md('T_own_xy','sx','T','owns this->x; owns this->y; ensures this->x == v; ensures this->y == old(this->y);')
md('F_own_xx','sx','T','owns this->x; owns this->x; ensures 0 == 1;')
md('T_all','sx','T','owns *this; ensures this->x == v; ensures this->y == old(this->y); ensures this->b == old(this->b);')
md('F_all','sx','T','owns *this; ensures this->x == old(this->x);')
md('F_adj','sx','T','owns this->x; ensures viewable((&this->x)[0..2]);')
for k in (0,1,4,8): md(f'F_by{k}','sx','T',f'owns *this; requires {k}u64 < sizeof(T); ensures (&this->x as (uint8 *))[{k}] == old((&this->x as (uint8 *))[{k}]);')
for k in (1,2,8): md(f'F_raw{k}','sx','T',f'owns *this; ensures ((this) as (uint8 *))[{k}] == old(((this) as (uint8 *))[{k}]);')
env=dict(os.environ,RUST_MIN_STACK='8388608',CLICK_CPP_EXPORTER='/home/user/click/target/cpp-exporter/click-cpp-exporter')
for bn in sys.argv[1:]:
  print('==',bn)
  for n in sorted(os.listdir(D)):
    if not n.endswith('.md'): continue
    r=subprocess.run([f'{S}/bin/click-{bn}','verify',n],cwd=D,env=env,capture_output=True,text=True)
    o=' | '.join(l.strip() for l in (r.stdout+r.stderr).split('\n') if l.strip())
    print(n,r.returncode,'BAD' if r.returncode==0 and n[0]=='F' else 'lost' if r.returncode and n[0]=='T' else '',o[:300] if r.returncode else '')
