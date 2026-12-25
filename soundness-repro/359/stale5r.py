# rows: every way a local with storage is given a new value, then read through a borrow. stale3.py bin...
import subprocess,json,os,sys,tempfile,re
S='/tmp/claude-0/s/591644848745/scratchpad'; env=dict(os.environ,RUST_MIN_STACK='8388608',CLICK_CHARON='/home/user/click/target/charon/debug/charon')
O='Option<u32>'
ST='#[derive(Clone, Copy)] pub struct St { pub e: Option<u32>, pub n: u32 }'
R=[] # (label, pre, rust fn, click sig, true claim, false claim, proof)
def r(label,fn,sig,t,f,pre='',proof='',roots=()): R.append((label,pre,fn,sig,t,f,proof,roots))
A=f'(a: {O}, y: {O})'; H=f'pub fn f(mut a: {O}, y: {O})'

r('swap by temp',f'pub fn f(mut a: {O}, mut y: {O}) -> {O} {{ let t = a; a = y; y = t; let q = &a; *q }}',f'{A} -> {O}','result == old(y)','result == old(a)')
r('swap other side',f'pub fn f(mut a: {O}, mut y: {O}) -> {O} {{ let t = a; a = y; y = t; let q = &y; *q }}',f'{A} -> {O}','result == old(a)','result == old(y)')
r('match arm',f'{H} -> {O} {{ match y {{ Some(v) => {{ a = y; }} None => {{}} }} let q = &a; *q }}',f'{A} -> {O}',f'y == {O}::None implies result == a','result == a')
r('unreachable',f'{H} -> u32 {{ a = None; let q = &a; match *q {{ Some(v) => 1, None => 0 }} }}',f'{A} -> u32','result == 0u32','result == 1u32')
r('unreachable 2',f'pub fn f(mut a: {O}) -> u32 {{ a = Some(3); let q = &a; match *q {{ Some(v) => v, None => 9 }} }}',f'(a: {O}) -> u32','result == 3u32',f'a == {O}::None implies result == 9u32')
r('assign twice',f'pub fn f(mut a: {O}, x: {O}, y: {O}) -> {O} {{ a = x; a = y; let q = &a; *q }}',f'(a: {O}, x: {O}, y: {O}) -> {O}','result == y','result == x')
r('self',f'{H} -> {O} {{ a = a; let q = &a; *q }}',f'{A} -> {O}','result == a','result == y')
r('two locals',f'{H} -> {O} {{ let mut b = y; let p = &mut b; a = *p; *p = None; let q = &a; *q }}',f'{A} -> {O}','result == y','result == '+O+'::None')
r('return a',f'{H} -> {O} {{ let p = &mut a; *p = None; a = y; a }}',f'{A} -> {O}','result == y','result == '+O+'::None')
hole=0
only=os.environ.get('ONLY')
for label,pre,fn,sig,t,f,proof,roots in R:
  if only and not re.search(only,label): continue
  d=tempfile.mkdtemp(); os.chdir(d); open('a.rs','w').write(fn+'\n')
  json.dump({"units":{"a":{"language":"rust","sources":{"a.rs":{}},"crate":{"name":"a","edition":"2021","features":[],"roots":["a::f"],"files":["a.rs"]}}}},open('click.project.json','w'))
  out=[]
  for kind,c in (('T',t),('F',f)):
    open('a.click','w').write(f'verifying "a.rs";\nfn a::f{sig} {{ ensures {c}; }}\n')
    res='';why=''
    for b in sys.argv[1:]:
      try: x=subprocess.run([f'{S}/click-{b}','verify','a.click'],capture_output=True,text=True,env=env,timeout=100); ok=x.returncode==0
      except subprocess.TimeoutExpired: ok=False; x=None
      res+='V' if ok else 'r'
      if not ok: why=' '.join(l.strip() for l in ((x.stdout+x.stderr) if x else 'timeout').split('\n') if l.strip() and 'refresh' not in l)[:210]
    if kind=='F' and res.endswith('V'): hole+=1; why='<<< HOLE'
    elif res.endswith('V'): why=''
    out.append(f'{kind}:{res} {why if kind=="T" or "HOLE" in why else ""}')
  print(f'{label:20}',' | '.join(out)); sys.stdout.flush(); os.chdir('/'); subprocess.run(['rm','-rf',d])
print('holes',hole)
