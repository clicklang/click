import os,json,re
B='/tmp/claude-0/s/559362094638/scratchpad/p3/7642o/'
S='''pub struct W<T> { pub v: T, pub n: u32 }
pub struct D<T, U> { pub a: T, pub b: U, pub n: u32 }
pub fn mk<T>(v: T, n: u32) -> W<T> { W { v, n } }
pub fn dis<T>(w: W<T>) { let _ = w; }
pub fn id<T>(w: W<T>) -> W<T> { w }
'''
SC='fn k::mk<T>(v: T, n: u32) -> k::W<T> { ensures result.v == v; ensures result.n == n; }\nfn k::dis<T>(w: k::W<T>) { }\nfn k::id<T>(w: k::W<T>) -> k::W<T> { ensures result.n == w.n; ensures result.v == w.v; }\n'
def c(n,sig,ens,body,roots=('mk','dis','id'),ex='',exc='',rx=()):
    d=B+n; os.makedirs(d+'/src',exist_ok=True); fn=re.match(r'\w+',sig).group(0)
    open(d+'/src/lib.rs','w').write(S+ex+'pub fn %s { %s }\n'%(sig,body))
    open(d+'/click.project.json','w').write(json.dumps({"units":{"u":{"language":"rust","sources":{"src/lib.rs":{}},"crate":{"name":"k","edition":"2021","features":[],"roots":["k::"+r for r in list(roots)+list(rx)+[fn]],"files":["src/lib.rs"]}}}}))
    q=re.sub(r'\b([WD])<',r'k::\1<',sig).replace('mut ','',0)
    q=re.sub(r'\bmut (\w+:)',r'\1',q)
    open(d+'/t.click','w').write('verifying "src/lib.rs";\n'+SC+exc+'fn k::%s { %s }\n'%(q,ens))
def p(n,sig,body,t,f,**k): c('T_'+n,sig,'ensures %s;'%t,body,**k); c('F_'+n,sig,'ensures %s;'%f,body,**k)
G='f<T>(a: W<T>, b: W<T>)'
p('two',G+' -> W<T>','dis(a); b','result.n == b.n','result.n == a.n'); p('swap',G+' -> W<T>','let c = a; let d = b; dis(c); d','result.n == b.n','result.n == a.n'); p('reas','f<T>(mut a: W<T>, b: W<T>) -> W<T>','dis(a); a = b; a','result.n == b.n','result.n == a.n'); p('reas2',G+' -> W<T>','let mut c = a; dis(c); c = b; c','result.n == b.n','result.n == a.n')
p('drop',G+' -> W<T>','let mut c = a; c = b; c','result.n == b.n','result.n == a.n'); p('num',G+' -> u32','let n = a.n; dis(a); let m = b.n; dis(b); if n == m { 1 } else { 0 }','a.n == b.n implies result == 1u32','result == 1u32'); p('fld','f<T>(mut a: W<T>) -> W<T>','a.n = 7; a','result.n == 7u32','result.n == a.n'); p('fldc','f<T>(a: W<T>) -> W<T>','let mut c = a; c.n = 7; id(c)','result.n == 7u32','result.n == a.n'); p('fldv','f<T>(a: W<T>) -> W<T>','let mut c = a; c.n = 7; c','result.v == a.v','result.v == a.v and result.n == a.n')
p('mov','f<T>(a: W<T>, x: T) -> W<T>','let W { v, n } = a; dis(mk(v, n)); mk(x, 3)','result.v == x','result.v == a.v'); p('rep','f<T>(a: W<T>, x: T) -> W<T>','let mut c = a; let o = c.v; c.v = x; dis(mk(o, 1)); c','result.v == x','result.v == a.v')
D='f<T, U>(a: W<T>, b: W<U>)'
p('szs',D+' -> W<U>','dis(a); id(b)','result.n == b.n','result.n == a.n'); p('sz2',D+' -> u32','let c = a; let d = b; let n = c.n; dis(d); dis(c); n','result == a.n','result == b.n'); p('szd','f<T, U>(a: D<T, U>, b: D<U, T>) -> D<T, U>','let c = b; let n = c.n; let mut d = a; d.n = n; d','result.n == b.n','result.n == a.n')
p('ref','f<T>(a: W<T>, b: W<T>) -> W<T>','let mut c = a; { let r = &mut c; r.n = 9; } dis(b); c','result.n == 9u32','result.n == a.n'); p('refs','f<T>(a: &mut W<T>, b: W<T>)','a.n = b.n; dis(b);','a.n == b.n','a.n == old(a.n)')
for ty,l in(('u32','3u32'),('u64','3u64'),('u8','3u8'),('Box<u32>','Box::new(3u32)')):
    p('in_'+re.sub(r'\W','',ty),'f(x: u32) -> u32','let w = mk(%s, x); let z = 5u32; let c = id(w); let n = c.n; dis(c); if z == 5 { n } else { 0 }'%l,'result == x','result == 5u32')
p('loop','f<T>(a: W<T>) -> W<T>','let mut c = a; let mut i = 0u32; while i < 1 { c = id(c); i += 1; } c','1 == 1','result.n == 4u32'); p('br','f<T>(a: W<T>, b: W<T>, q: bool) -> W<T>','let c; if q { dis(b); c = a; } else { dis(a); c = b; } c','q implies result.n == a.n','result.n == a.n')
