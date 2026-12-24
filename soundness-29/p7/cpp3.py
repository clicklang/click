import subprocess,os,sys
S='/tmp/claude-0/s/559362094638/scratchpad'; D=S+'/p7/cpp3'; os.makedirs(D,exist_ok=True)
def md(n,src,cl,tpl='K<T>',fn='use'):
  open(f'{D}/{n}.md','w').write(f'# x\n\n```cpp filename=cell.cpp function={fn} profile=normal_only templates={tpl}\n{src}```\n\n```click\nverifying "cell.cpp";\n{cl}```\n\n```expect\npass\n```\n')
for n,c in (('cc','(unsigned char *)&a'),('rc','reinterpret_cast<unsigned char *>(&a)')):
  s=f'''template<class T> class K {{ int z = 0; public: unsigned char f(T& a, T v) const noexcept {{ unsigned char* p = {c}; p[9] = 1; a = v; return p[9]; }} }};
unsigned char use(const K<int>& k, int& c, int x) noexcept {{ return k.f(c, x); }}
'''
  md('F_ref_'+n,s,'template<class T> uint8 K<T>::f(T& a, T v) const { views *this; requires 9u64 < sizeof(T); owns a; ensures result == 1u8; }\n')
for n,c in (('cc','(T *)p'),('rc','reinterpret_cast<T *>(p)')):
  s=f'''extern "C" void* malloc(unsigned long); extern "C" void free(void*);
template<class T> class K {{ int z = 0; public: unsigned char f(T v) const noexcept {{ unsigned char* p = (unsigned char*)malloc(72); if (!p) return 1; p[9] = 1; *({c}) = v; unsigned char r = p[9]; free(p); return r; }} }};
unsigned char use(const K<int>& k, int x) noexcept {{ return k.f(x); }}
'''
  md('F_heap_'+n,s,'template<class T> uint8 K<T>::f(T v) const { views *this; requires 9u64 < sizeof(T); requires sizeof(T) <= 72u64; ensures result == 1u8; }\n')
  s=f'''static unsigned char buf[72];
template<class T> class K {{ int z = 0; public: unsigned char f(T v) const noexcept {{ unsigned char* p = buf; p[9] = 1; *({c}) = v; return p[9]; }} }};
unsigned char use(const K<int>& k, int x) noexcept {{ return k.f(x); }}
'''
  md('F_stat_'+n,s,'template<class T> uint8 K<T>::f(T v) const { views *this; owns buf[0..72]; requires 9u64 < sizeof(T); requires sizeof(T) <= 72u64; ensures result == 1u8; }\n')
env=dict(os.environ,RUST_MIN_STACK='8388608',CLICK_CPP_EXPORTER='/home/user/click/target/cpp-exporter/click-cpp-exporter')
for bn in sys.argv[1:]:
  print('==',bn)
  for n in sorted(os.listdir(D)):
    if not n.endswith('.md'): continue
    r=subprocess.run([f'{S}/bin/click-{bn}','capture',n],cwd=D,env=env,capture_output=True,text=True) if 0 else subprocess.run([f'{S}/bin/click-{bn}','verify',n],cwd=D,env=env,capture_output=True,text=True)
    o=' | '.join(l.strip() for l in (r.stdout+r.stderr).split('\n') if l.strip())
    print(n,r.returncode,'BAD' if r.returncode==0 else '',o[:400])
