import subprocess,os,sys
S='/tmp/claude-0/s/591644848745/scratchpad';D=S+'/op4/st11';os.makedirs(D,exist_ok=True);os.chdir(D)
env=dict(os.environ,CLICK_CHARON='/home/user/click/target/charon/debug/charon',RUST_MIN_STACK='8388608')
O='Option<u32>'; forms=[
('scope',f'{{ let r; {{ let mut b = a; let q = &b; rd(q); b = y; r = rd(&b); }} r }}','result == y','result == a'),
('payload',f'{{ let w = Some(1u32); match w {{ Some(v) => {{ let mut b = a; rd(&b); b = y; rd(&b) }} None => y }} }}','result == y','result == a'),
('closure',f'{{ let mut b = a; rd(&b); let mut g = || {{ b = y; }}; g(); rd(&b) }}','result == y','result == a'),
('closure param',f'{{ let mut g = || {{ a = y; }}; g(); rd(&a) }}','result == y','result == a'),
('shadow',f'{{ let mut a = a; rd(&a); a = y; let q = &a; *q }}','result == y','result == old(a)'),
('wr local',f'{{ let mut b = a; wr(&mut b, y); b = a; rd(&b) }}','result == a','result == y'),
('wr local 2',f'{{ let mut b = a; b = y; wr(&mut b, a); let c = b; b = y; let d = b; b = c; rd(&b) }}','result == a','result == y'),
('ref kept',f'{{ let mut b = a; let mut e = y; let mut q = &b; q = &e; rd(q) }}','result == y','result == a'),
('ref mut swap',f'{{ let mut b = a; let mut e = y; {{ let p = &mut b; let r = &mut e; let t = *p; *p = *r; *r = t; }} let z = b; b = e; rd(&b) }}','result == a','result == y'),
('unborrowed local',f'{{ let mut b = a; b = y; let c = b; b = a; c }}','result == y','result == a'),
('borrowed late',f'{{ let mut b; if c {{ b = a; }} else {{ b = y; }} b = y; let q = &b; *q }}','result == y','result == a'),
('loop borrow',f'{{ let mut b = a; let mut i = 0u32; while i < 1 {{ b = y; rd(&b); i = 1; }} b = a; rd(&b) }}','result == a','result == y'),
('let else ref',f'{{ let mut b = a; let k = &mut b; let k2 = &mut *k; *k2 = y; b = a; b = y; rd(&b) }}','result == y','result == a'),
]
def run(src,cl,b):
  open('a.rs','w').write(src);open('a.click','w').write(cl)
  subprocess.run('rm -rf .click',shell=True)
  p=subprocess.run([f'{S}/click-{b}','verify','a.click'],env=env,capture_output=True,text=True);return p
h=0
def row(n,src,mk,t,f,bs):
  global h
  v={}
  for k,e in(('T',t),('F',f)):
    v[k]=''
    for b in bs:
      p=run(src,mk(e),b); v[k]+='V' if p.returncode==0 else 'r'; last=p.stdout+p.stderr
      if k=='F' and p.returncode==0: h+=1; print('<<< HOLE',b)
      if k=='T' and p.returncode: note=' '.join([l for l in last.splitlines() if 'refresh' not in l and l.strip()][:3])[:230]; v['n']=note
  print(f"{n:18} T:{v['T']} F:{v['F']} {v.get('n','')}")
bs=sys.argv[1:]
def proj(roots): open('click.project.json','w').write('{"units":{"a":{"language":"rust","sources":{"a.rs":{}},"crate":{"name":"a","edition":"2021","features":[],"roots":[%s],"files":["a.rs"]}}}}'%','.join('"a::%s"'%r for r in roots))
for ty,g in (('Option<u32>',''),('Option<T>','T'),('Result<u32, u8>',''),('Kk','')):
  proj(['rd','wr','f'])
  gd='<T: Copy>' if g else ''; gs='<T>' if g else ''
  pre='#[derive(Clone, Copy)] pub enum Kk { A(u32), B }\n' if ty=='Kk' else ''
  fix=lambda s:(s.replace('Some(1u32)','Some(1u32)'))
  for n,body,t,f in forms:
    src=pre+f'pub fn rd{gd}(p: &{ty}) -> {ty} {{ *p }}\npub fn wr{gd}(p: &mut {ty}, y: {ty}) {{ *p = y; }}\npub fn f{gd}(mut a: {ty}, y: {ty}, c: bool) -> {ty} {body}\n'
    mk=lambda e:f'verifying "a.rs";\nfn a::rd{gs}(p: &{ty}) -> {ty} {{ views *p; ensures result == *p; }}\nfn a::wr{gs}(p: &mut {ty}, y: {ty}) {{ owns *p; ensures *p == y; }}\nfn a::f{gs}(a: {ty}, y: {ty}, c: bool) -> {ty} {{ ensures {e}; }}\n'
    row(ty[:9]+' '+n,src,mk,t,f,bs)
proj(['f'])
V='Vec<u32>'
for n,sg,body,t,f in (('vec local',f'a: {V}, y: {V}','{ let mut b = a; let k = b.len(); let z = b; b = y; let q = &b; q.len() }','result == old(y.len())','result == old(a.len())'),('vec param',f'mut a: {V}, y: {V}','{ let k = a.len(); let z = a; a = y; let q = &a; q.len() }','result == old(y.len())','result == old(a.len())'),('vec overwrite',f'mut a: {V}, y: {V}','{ a = y; a.len() }','result == old(y.len())','result == old(a.len())')):
  row(n,f'pub fn f({sg}) -> usize {body}\n',lambda e:f'verifying "a.rs";\nfn a::f(a: {V}, y: {V}) -> usize {{ ensures {e}; }}\n',t,f,bs)
print('holes',h)
