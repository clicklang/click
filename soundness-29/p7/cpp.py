import subprocess,os,sys
S='/tmp/claude-0/s/559362094638/scratchpad'
A='''template<class T> class Cell {
    T value;
    unsigned long count = 0;

public:
    void set(T v) noexcept { value = v; }
    void put(T& out, T v) const noexcept { out = v; }
};
void use(Cell<int>& c, Cell<unsigned char>& d, int x, unsigned char y) noexcept { c.set(x); d.set(y); c.put(x, x); }
'''
def md(n,cl,funs='use',src=A):
  open(f'{S}/p7/cpp/{n}.md','w').write(f'# x\n\n```cpp filename=cell.cpp function={funs} profile=normal_only templates=Cell<T>\n{src}```\n\n```click\nverifying "cell.cpp";\n{cl}```\n\n```expect\npass\n```\n')
P='template<class T> void Cell<T>::put(T& out, T v) const {{ views *this; owns out; {} }}\n'
ST='template<class T> void Cell<T>::set(T v) {{ owns *this; {} }}\n'
b='(&out as (uint8 *))'
md('F_put8',P.format(f'requires 8u64 < sizeof(T); ensures {b}[8] == old({b}[8]);'))
md('F_put3',P.format(f'requires 3u64 < sizeof(T); ensures {b}[3] == old({b}[3]);'))
md('T_put',P.format('ensures out == v;'))
f='(&this->value as (uint8 *))'
md('F_set8',ST.format(f'requires 8u64 < sizeof(T); ensures {f}[8] == old({f}[8]);'))
md('F_set1',ST.format(f'requires 1u64 < sizeof(T); ensures {f}[1] == old({f}[1]);'))
md('T_set',ST.format('ensures this->value == v; ensures this->count == old(this->count);'))
t='((this) as (uint8 *))'
md('F_thisset8',ST.format(f'ensures {t}[8] == old({t}[8]);'))
md('F_thisset0',ST.format(f'ensures {t}[0] == old({t}[0]);'))
md('F_count8',ST.format(f'ensures address(&this->count) == address(this) + 8u64;'))
md('F_sizeT',ST.format(f'ensures sizeof(T) == 8u64;'))
md('F_sizeC',ST.format(f'ensures sizeof(Cell<T>) == 16u64;'))
md('F_view',P.format('ensures viewable((&out as (uint8 *))[0..8]);'))
md('F_view1',P.format('ensures viewable((&out as (uint8 *))[0..2]);'))
env=dict(os.environ,RUST_MIN_STACK='8388608',CLICK_CPP_EXPORTER='/home/user/click/target/cpp-exporter/click-cpp-exporter')
for bn in sys.argv[1:]:
  print('==',bn)
  for n in sorted(os.listdir(S+'/p7/cpp')):
    r=subprocess.run([f'{S}/bin/click-{bn}','verify',n],cwd=S+'/p7/cpp',env=env,capture_output=True,text=True)
    o=' | '.join(l.strip() for l in (r.stdout+r.stderr).split('\n') if l.strip())
    print(n,r.returncode,'BAD' if r.returncode==0 and n[0]=='F' else '',o[:260] if r.returncode else '')
