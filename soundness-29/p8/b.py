import subprocess,os,sys,shutil
S='/tmp/claude-0/s/559362094638/scratchpad'; D=S+'/p8/c'
H='#include <string.h>\nstruct s { int a; _Bool b; };\n'
G='int get(struct s *v) { return v->b; }\n'; GC='int32 get(struct s* v) { views *v; ensures 0 <= result; ensures result <= 1; }\n'
X='unsigned char x[8] = {2,2,2,2,2,2,2,2}; '; OK=X.replace('2','1')
CP='void copy(unsigned char *d, const unsigned char *s, size_t n) { memcpy(d, s, n); }\n'
CC='''void copy(uint8* d, const uint8* s, uint64 n) {
 requires n == 0u64 implies d != 0; requires n == 0u64 implies s != 0;
 views uninitialized(s[0..n]); owns uninitialized(d[0..n]);
 ensures representation(d[0..n]) == old(representation(s[0..n]));
}
'''
P={}
def p(n,c,k,h=H): P[n]=(h+c,'verifying "t.c";\nimport click::bytes;\n'+k)
V='(unsigned char *)(void *)'
p('F1',G+'int f(void) { '+X+'struct s v; memcpy(&v, x, 8); return get(&v); }\n',GC+'int32 f() { ensures result <= 1; }\n')
p('F2',G+'int f(void) { '+X+'struct s v; memcpy(&v, x, 8); int r = get(&v); return r == 0 || r == 1; }\n',GC+'int32 f() { ensures result == 1; }\n')
p('F3',G+CP+'int f(void) { '+X+f'struct s v; copy({V}&v, x, 8); return get(&v); }}\n',GC+CC+'int32 f() { ensures result <= 1; }\n')
p('F4',CP+f'int f(struct s *v, const unsigned char *x) {{ copy({V}v, x, 8); return v->b; }}\n',CC+'int32 f(struct s* v, const uint8* x) { owns *v; views x[0..8]; ensures result <= 1; }\n')
p('F4b',CP+f'int f(struct s *v, const unsigned char *x) {{ copy({V}v, x, 8); return v->b; }}\n',CC+'int32 f(struct s* v, const uint8* x) { owns *v; views x[0..8]; requires x[4] == 2u8; ensures result <= 1; }\n')
p('F5','int f(struct s *v, const unsigned char *x) { memcpy(v, x, 8); return v->b; }\n','int32 f(struct s* v, const uint8* x) { owns *v; views x[0..8]; ensures result <= 1; }\n')
PUT='void put(unsigned char *d) { d[4] = 2; }\n'; PC='void put(uint8* d) { owns d[0..8]; }\n'
p('F6',PUT+f'int f(struct s *v) {{ put({V}v); return v->b; }}\n',PC+'int32 f(struct s* v) { owns *v; ensures result <= 1; }\n')
p('F7',G+PUT+f'int f(void) {{ struct s v; v.a = 1; v.b = 1; put({V}&v); return get(&v); }}\n',GC+PC+'int32 f() { ensures result <= 1; }\n')
p('F8',G+'int f(void) { struct s v; memset(&v, 2, 8); return get(&v); }\n',GC+'int32 f() { ensures result <= 1; }\n')
p('F9','int f(void) { struct t x; x.a = 1; x.c = 2; struct s v; v.a = 1; v.b = 1; memcpy(&v, &x, 8); return v.b; }\n','int32 f() { ensures result <= 1; }\n',H+'struct t { int a; unsigned char c; };\n')
p('F10',G+'int f(void) { '+X+'struct s v; memcpy(&v, x, 8); return get(&v); }\n',GC+'int32 f() { ensures 0 == 1; }\n')
# my variants
p('F11','int f(void) { '+X+'struct s v; memcpy(&v, x, 8); struct s w = v; return w.b; }\n','int32 f() { ensures result <= 1; }\n')
p('F12','int f(void) { '+X+'struct s v; memcpy(&v, x, 8); struct s w; w = v; return w.b; }\n','int32 f() { ensures result <= 1; }\n')
p('F13','int f(void) { '+X+'struct s v; struct s w; memcpy(&v, x, 8); memcpy(&w, &v, 8); return w.b; }\n','int32 f() { ensures result <= 1; }\n')
p('F14','int f(void) { '+X+'_Bool b; memcpy(&b, x, 1); return b; }\n','int32 f() { ensures result <= 1; }\n')
p('F15','int f(void) { '+X+'struct s v[2]; memcpy(&v[1], x, 8); return v[1].b; }\n','int32 f() { ensures result <= 1; }\n')
p('F16','int f(void) { '+X+'struct s v; memcpy(&v, x, 8); return v.b ? 1 : 0; }\n','int32 f() { ensures result == 1; }\n')
p('F17','int f(void) { '+X+'struct s v; memcpy(&v, x, 8); if (v.b) return 1; return 0; }\n','int32 f() { ensures result == 1; }\n')
p('F18','struct s g(const unsigned char *x) { struct s v; memcpy(&v, x, 8); return v; }\nint f(void) { '+X+'struct s v; v = g(x); return v.b; }\n','struct s g(const uint8* x) { views x[0..8]; }\nint32 f() { ensures result <= 1; }\n')
p('F19','void fill(struct s *v, const unsigned char *x) { memcpy(v, x, 8); }\nint f(void) { '+X+'struct s v; v.a = 0; v.b = 0; fill(&v, x); return v.b; }\n','void fill(struct s* v, const uint8* x) { owns *v; views x[0..8]; }\nint32 f() { ensures result <= 1; }\n')
p('F20','struct o { int z; struct s i; };\nint f(void) { unsigned char x[12] = {2,2,2,2,2,2,2,2,2,2,2,2}; struct o v; memcpy(&v, x, 12); return v.i.b; }\n','int32 f() { ensures result <= 1; }\n')
p('F21','int f(void) { '+X+'struct s v; memmove(&v, x, 8); return v.b; }\n','int32 f() { ensures result <= 1; }\n')
p('F22',CP+f'int f(void) {{ {X}struct s v; struct s w; copy({V}&v, x, 8); copy({V}&w, {V}&v, 8); return w.b; }}\n',CC+'int32 f() { ensures result <= 1; }\n')
p('F23','struct s *mk(void); \nint f(void) { '+X+'struct s *p = malloc(8); if (!p) return 0; memcpy(p, x, 8); int r = p->b; free(p); return r; }\n','int32 f() { ensures result <= 1; }\n','#include <stdlib.h>\n'+H)
p('F24','struct s gg;\nint f(void) { '+X+'memcpy(&gg, x, 8); return gg.b; }\n','int32 f() { owns gg; ensures result <= 1; }\n')
p('F25',G+'int f(void) { '+X+'int r = 0; for (int i = 0; i < 2; i++) { struct s v; memcpy(&v, x, 8); r = get(&v); } return r; }\n',GC+'int32 f() { ensures result <= 1; } by { step_until(loop(0).entry); loop { invariant 0 <= i; invariant i <= 2; invariant 0 <= r; invariant r <= 1; decreases 2 - i; } step_until(function.exit); close(); }\n')
p('F26','union u { _Bool b; unsigned char c; };\nint f(void) { union u v; v.c = 2; return v.b; }\n','int32 f() { ensures result <= 1; }\n')
# true
p('T_ctl','void f(struct s *v, const unsigned char *x) { memcpy(v, x, 8); }\n','void f(struct s* v, const uint8* x) { owns *v; views x[0..8]; ensures 0 == 0; }\n')
p('T_ctlu','void f(struct s *v, const unsigned char *x) { memcpy(v, x, 8); }\n','void f(struct s* v, const uint8* x) { owns uninitialized(*v); views x[0..8]; ensures 0 == 0; }\n')
p('T_ctlr','void f(struct s *v, const unsigned char *x) { memcpy(v, x, 8); }\n','void f(struct s* v, const uint8* x) { owns *v; views x[0..8]; requires x[4] <= 1u8; ensures 0 == 0; }\n')
p('T_good',G+'int f(void) { '+OK+'struct s v; memcpy(&v, x, 8); return get(&v); }\n',GC+'int32 f() { ensures result <= 1; }\n')
p('T_good1','int f(void) { '+OK+'struct s v; memcpy(&v, x, 8); return v.b; }\n','int32 f() { ensures result == 1; }\n')
p('T_goodp','int f(struct s *v, const unsigned char *x) { memcpy(v, x, 8); return v->b; }\n','int32 f(struct s* v, const uint8* x) { owns *v; views x[0..8]; requires x[4] <= 1u8; ensures result <= 1; }\n')
p('T_goodw',CP+f'int f(struct s *v, const unsigned char *x) {{ copy({V}v, x, 8); return v->b; }}\n',CC+'int32 f(struct s* v, const uint8* x) { owns *v; views x[0..8]; requires x[4] <= 1u8; ensures result <= 1; }\n')
p('T_cps','int f(void) { struct s v; struct s w; v.a = 1; v.b = 1; memcpy(&w, &v, 8); return w.b; }\n','int32 f() { ensures result == 1; }\n')
p('T_cpsp','int f(struct s *v, struct s *w) { memcpy(w, v, 8); return w->b; }\n','int32 f(struct s* v, struct s* w) { views *v; owns *w; ensures result <= 1; }\n')
p('T_cpsw',CP+f'int f(struct s *v, struct s *w) {{ copy({V}w, {V}v, 8); return w->b; }}\n',CC+'int32 f(struct s* v, struct s* w) { views *v; owns *w; ensures result <= 1; }\n')
p('T_as','int f(struct s *v, struct s *w) { *w = *v; return w->b; }\n','int32 f(struct s* v, struct s* w) { views *v; owns *w; ensures result <= 1; }\n')
p('T_ms','int f(void) { struct s v; memset(&v, 0, 8); return v.b; }\n','int32 f() { ensures result == 0; }\n')
p('T_msg',G+'int f(void) { struct s v; memset(&v, 0, 8); return get(&v); }\n',GC+'int32 f() { ensures result <= 1; }\n')
p('T_aft','int f(void) { '+X+'struct s v; memcpy(&v, x, 8); v.b = 1; return v.b; }\n','int32 f() { ensures result == 1; }\n')
p('T_afta','int f(void) { '+X+'struct s v; memcpy(&v, x, 8); return v.a; }\n','int32 f() { }\n')
p('T_puto',PUT+f'void f(struct s *v) {{ put({V}v); v->b = 0; }}\n',PC+'void f(struct s* v) { owns *v; }\n')
p('T_get',G,GC)

GN='int get(struct o *v) { return v->i.b; }\n'
p('F_nest','struct o { int q; struct s i; };\n'+GN+'int f(void) { unsigned char x[12] = {2,2,2,2,2,2,2,2,2,2,2,2}; struct o v; memcpy(&v, x, 12); int r = get(&v); return r == 0 || r == 1; }\n',GC.replace('struct s*','struct o*')+'int32 f() { ensures result == 1; }\n')
TA='struct t { int a; _Bool b[4]; };\nint get(struct t *v) { return v->b[2]; }\n'
p('F_arr',TA+'int f(void) { '+X+'struct t v; memcpy(&v, x, 8); int r = get(&v); return r == 0 || r == 1; }\n',GC.replace('struct s*','struct t*')+'int32 f() { ensures result == 1; }\n')
for q,init in (('p1','unsigned char x[8]; x[4] = 2; '),('p2','unsigned char x[8]; x[0] = 1; x[1] = 1; x[2] = 1; x[3] = 1; x[4] = 2; '),('p3','struct t2 x; x.a = 1; x.c = 2; ')):
  src='&x' if q=='p3' else 'x'; h=H+('struct t2 { int a; unsigned char c; };\n' if q=='p3' else '')
  p('F_'+q,f'int f(void) {{ {init}struct s v; memcpy(&v, {src}, 8); return v.b; }}\n','int32 f() { ensures result <= 1; }\n',h)
  p('F_'+q+'r',f'int f(void) {{ {init}struct s v; memcpy(&v, {src}, 8); int r = v.b; return r == 0 || r == 1; }}\n','int32 f() { ensures result == 1; }\n',h)
  p('F_'+q+'w',CP+f'int f(void) {{ {init}struct s v; copy({V}&v, {V}{src}, 8); return v.b; }}\n',CC+'int32 f() { ensures result <= 1; }\n',h)
  p('F_'+q+'c','int gb(_Bool *b) { return *b; }\n'+f'int f(void) {{ {init}struct s v; memcpy(&v, {src}, 8); return gb(&v.b); }}\n','int32 gb(_Bool* b) { views b[0..1]; ensures result <= 1; }\nint32 f() { ensures result <= 1; }\n',h)
  p('F_'+q+'h',f'int f(struct s *v) {{ {init}memcpy(v, {src}, 8); return v->b; }}\n','int32 f(struct s* v) { owns uninitialized(*v); ensures result <= 1; }\n',h)
  p('T_'+q+'g',f'int f(void) {{ {init.replace("= 2;","= 1;")}struct s v; memcpy(&v, {src}, 8); return v.b; }}\n','int32 f() { ensures result == 1; }\n',h)
def run(n,b):
  d=f'{D}/{b}/{n}'; os.makedirs(d,exist_ok=True); c,k=P[n]
  open(d+'/t.c','w').write(c); open(d+'/t.click','w').write(k)
  try: r=subprocess.run([f'{S}/bin/click-{b}','verify','t.click'],cwd=d,env=dict(os.environ,RUST_MIN_STACK='8388608'),capture_output=True,text=True,timeout=120)
  except subprocess.TimeoutExpired: return 124,'timeout'
  return r.returncode,' | '.join(l.strip() for l in (r.stdout+r.stderr).split('\n') if l.strip())
if __name__=='__main__':
  bs=sys.argv[1].split(','); from concurrent.futures import ThreadPoolExecutor
  import re; pat=sys.argv[2] if len(sys.argv)>2 else ''
  def one(n): return n,[run(n,b) for b in bs]
  with ThreadPoolExecutor(4) as ex:
    for n,rs in ex.map(one,[n for n in P if re.search(pat,n)]):
      bad=(rs[-1][0]==0)==(n[0]=='F'); print(n,*[r[0] for r in rs],('<<< BAD' if n[0]=='F' else '<<< lost') if bad else '',rs[-1][1][:330] if rs[-1][0] else '')
