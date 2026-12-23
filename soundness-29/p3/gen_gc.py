import os,json,re
B='/tmp/claude-0/s/559362094638/scratchpad/p3/7642/'
S='''#[derive(Clone, Copy)] pub struct G<T: Copy> { pub v: T, pub n: u32 }
#[derive(Clone, Copy)] pub struct H<T: Copy, U: Copy> { pub a: T, pub b: U, pub n: u32 }
#[derive(Clone, Copy)] pub struct P { pub x: u32, pub y: u32 }
'''
def c(n,fn,sig,clauses,body,extra='',ex='',xr=()):
    d=B+n; os.makedirs(d+'/src',exist_ok=True)
    m=re.match(r'(\w+)(<.*?>)?\(',sig) 
    open(d+'/src/lib.rs','w').write(S+extra+'pub fn %s { %s }\n'%(sig,body))
    names=[m.group(1)]+list(xr)
    open(d+'/click.project.json','w').write(json.dumps({"units":{"u":{"language":"rust","sources":{"src/lib.rs":{}},"crate":{"name":"k","edition":"2021","features":[],"roots":["k::"+r for r in names],"files":["src/lib.rs"]}}}}))
    q=re.sub(r'\b([GHP])\b(?=[<,\) ]|$)',r'k::\1',sig)
    open(d+'/t.click','w').write('verifying "src/lib.rs";\n%sfn k::%s { %s }\n'%(ex,q,clauses))
cp='f<T: Copy>(d: &mut G<T>, s: &G<T>)'; O='owns *d; views *s; '
for n,e in {'eq':'*d == *s','v':'d.v == s.v','n':'d.n == s.n'}.items(): c('T_cp_'+n,'f',cp,O+'ensures %s;'%e,'*d = *s;')
for n,e in {'old':'*d == old(*d)','oldn':'d.n == old(d.n)','oldv':'d.v == old(d.v)','n1':'d.n == 1u32'}.items(): c('F_cp_'+n,'f',cp,O+'ensures %s;'%e,'*d = *s;')
cl='f<T: Copy>(s: &G<T>) -> u32'; V='views *s; '
c('T_loc','f',cl,V+'ensures result == s.n;','let mut l = *s; l.n'); c('F_loc','f',cl,V+'ensures result == 5u32;','let mut l = *s; let r = &mut l; r.n = 5; *r = *s; l.n'); c('T_loc5','f',cl,V+'ensures result == 5u32;','let mut l = *s; let r = &mut l; *r = *s; r.n = 5; l.n')
c('F_scal','f',cl,V+'ensures result == 7u32;','let mut z = 7u32; let mut l = *s; z = l.n; z'); c('T_scal','f',cl,V+'ensures result == 7u32;','let z = 7u32; let mut l = *s; l = *s; z'); c('T_scalr','f',cl,V+'ensures result == 7u32;','let mut z = 7u32; let zr = &mut z; let mut l = *s; let r = &mut l; *r = *s; z')
c('T_two','f','f<T: Copy>(d: &mut G<T>, s: &G<T>, z: &mut u32) -> u32',O+'owns *z; ensures result == 7u32;','*z = 7; *d = *s; *z'); c('F_two','f','f<T: Copy>(d: &mut G<T>, s: &G<T>, z: &mut u32) -> u32',O+'owns *z; ensures result == s.n;','*z = 7; *d = *s; *z')
c('F_other','f','f<T: Copy, U: Copy>(d: &mut H<T, U>, s: &H<U, T>)',O+'ensures d.n == s.n;','let k = *s; d.a = k.b; d.b = k.a;'); c('T_other','f','f<T: Copy, U: Copy>(d: &mut H<T, U>, s: &H<U, T>)',O+'ensures d.n == old(d.n);','let k = *s; d.a = k.b; d.b = k.a;')
c('F_swap','f','f<T: Copy>(d: &mut G<T>, s: &mut G<T>)','owns *d; owns *s; ensures *s == old(*s);','let h = *d; *d = *s; *s = h;'); c('T_swap','f','f<T: Copy>(d: &mut G<T>, s: &mut G<T>)','owns *d; owns *s; ensures *s == old(*d); ensures *d == old(*s);','let h = *d; *d = *s; *s = h;')
c('F_nest','f','f<T: Copy>(d: &mut G<G<T>>, s: &G<T>)',O+'ensures d.n == s.n;','d.v = *s;'); c('T_nest','f','f<T: Copy>(d: &mut G<G<T>>, s: &G<T>)',O+'ensures d.v == *s; ensures d.n == old(d.n);','d.v = *s;')
sw='pub fn put<T: Copy>(d: &mut G<T>, s: &G<T>) { *d = *s; }\n'; swc='fn k::put<T: Copy>(d: &mut k::G<T>, s: &k::G<T>) { owns *d; views *s; ensures *d == *s; }\n'
for ty,lit in (('u32','3u32'),('u8','3u8'),('u64','3u64'),('P','P { x: 3, y: 4 }')):
    b='let s = G { v: %s, n: 9 }; let mut d = G { v: %s, n: 1 }; let z = 7u32; put(&mut d, &s); '%(lit,lit)
    c('T_inst_'+ty,'g','g() -> u32','ensures result == 16u32;',b+'d.n + z',extra=sw,ex=swc,xr=('put',)); c('F_inst_'+ty,'g','g() -> u32','ensures result == 8u32;',b+'d.n + z',extra=sw,ex=swc,xr=('put',))
