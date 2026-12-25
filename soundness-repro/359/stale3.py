# rows: every way a local with storage is given a new value, then read through a borrow. stale3.py bin...
import subprocess,json,os,sys,tempfile,re
S='/tmp/claude-0/s/591644848745/scratchpad'; env=dict(os.environ,RUST_MIN_STACK='8388608',CLICK_CHARON='/home/user/click/target/charon/debug/charon')
O='Option<u32>'
ST='#[derive(Clone, Copy)] pub struct St { pub e: Option<u32>, pub n: u32 }'
R=[] # (label, pre, rust fn, click sig, true claim, false claim, proof)
def r(label,fn,sig,t,f,pre='',proof='',roots=()): R.append((label,pre,fn,sig,t,f,proof,roots))
A=f'(a: {O}, y: {O})'; H=f'pub fn f(mut a: {O}, y: {O})'
r('assign',f'{H} -> {O} {{ a = y; let q = &a; *q }}',f'{A} -> {O}','result == y','result == a')
r('written before',f'pub fn f(mut a: {O}, x: {O}, y: {O}) -> {O} {{ let p = &mut a; *p = x; a = y; let q = &a; *q }}',f'(a: {O}, x: {O}, y: {O}) -> {O}','result == y','result == x')
r('match',f'{H} -> u32 {{ a = y; let q = &a; match *q {{ Some(v) => v, None => 0 }} }}',f'{A} -> u32',f'y == {O}::None implies result == 0u32',f'a == {O}::None implies result == 0u32')
r('match ref',f'{H} -> u32 {{ a = y; match &a {{ Some(v) => *v, None => 0 }} }}',f'{A} -> u32',f'y == {O}::None implies result == 0u32',f'a == {O}::None implies result == 0u32')
r('if let',f'{H} -> u32 {{ a = y; let q = &a; if let Some(v) = q {{ return *v; }} 0 }}',f'{A} -> u32',f'y == {O}::None implies result == 0u32',f'a == {O}::None implies result == 0u32')
r('if let mut',f'{H} -> {O} {{ a = y; if let Some(v) = &mut a {{ *v = 1; }} let q = &a; *q }}',f'{A} -> {O}',f'y == {O}::None implies result == {O}::None',f'a == {O}::None implies result == {O}::None')
AC=f'(a: {O}, y: {O}, c: bool)'; HC=f'pub fn f(mut a: {O}, y: {O}, c: bool)'
r('one arm',f'{HC} -> {O} {{ if c {{ a = y; }} let q = &a; *q }}',f'{AC} -> {O}','c implies result == y','c implies result == a')
r('two arms',f'{HC} -> {O} {{ if c {{ a = y; }} else {{ a = None; }} let q = &a; *q }}',f'{AC} -> {O}','c implies result == y','result == a')
LP='step_until(loop(0).entry); execute_loop(loop(0)) { decreases n - i; invariant i <= n; %s } step_until(function.exit); close();'
r('replace',f'{H} -> {O} {{ let o = core::mem::replace(&mut a, y); let q = &a; *q }}',f'{A} -> {O}','result == y','result == a')
r('replace after',f'{H} -> {O} {{ a = y; core::mem::replace(&mut a, None) }}',f'{A} -> {O}','result == y','result == a')
r('take after',f'{H} -> {O} {{ a = y; a.take() }}',f'{A} -> {O}','result == y','result == a')
r('take then read',f'{H} -> {O} {{ a = y; let t = a.take(); let q = &a; *q }}',f'{A} -> {O}',f'result == {O}::None','result == y')
r('swap',f'pub fn f(mut a: {O}, mut y: {O}, z: {O}) -> {O} {{ a = z; core::mem::swap(&mut a, &mut y); let q = &y; *q }}',f'(a: {O}, y: {O}, z: {O}) -> {O}','result == z','result == a')
r('fresh local',f'{H} -> {O} {{ let mut b = a; b = y; let q = &b; *q }}',f'{A} -> {O}','result == y','result == a')
r('late init',f'{H} -> {O} {{ let b; b = y; let q = &b; *q }}',f'{A} -> {O}','result == y','result == a')
r('moved reinit',f'pub fn f(mut a: Vec<u32>, y: Vec<u32>) -> usize {{ let b = a; a = y; let q = &a; q.len() }}','(a: Vec<u32>, y: Vec<u32>) -> usize','result == old(y.len())','result == old(a.len())')
r('vec','pub fn f(mut a: Vec<u32>, y: Vec<u32>) -> usize { let k = a.len(); a = y; let q = &a; q.len() }','(a: Vec<u32>, y: Vec<u32>) -> usize','result == old(y.len())','result == old(a.len())')
r('vec push','pub fn f(mut a: Vec<u32>, y: Vec<u32>) -> usize { a = y; a.push(1); a.len() }','(a: Vec<u32>, y: Vec<u32>) -> usize','result == old(y.len()) + 1','result == old(a.len()) + 1')
r('box','pub fn f(mut a: Box<u32>, y: Box<u32>) -> u32 { a = y; *a }','(a: Box<u32>, y: Box<u32>) -> u32','result == old(*y)','result == old(*a)')
r('box mut','pub fn f(mut a: Box<u32>, y: Box<u32>) -> u32 { a = y; let q = &mut *a; *q }','(a: Box<u32>, y: Box<u32>) -> u32','result == old(*y)','result == old(*a)')
r('option box','pub fn g(p: &Option<Box<u32>>) -> u32 { match p { Some(b) => 1, None => 0 } }\npub fn f(mut a: Option<Box<u32>>, y: Option<Box<u32>>) -> u32 { a = y; match &a { Some(b) => 1, None => 0 } }','(a: Option<Box<u32>>, y: Option<Box<u32>>) -> u32','y == Option<Box<u32>>::None implies result == 0u32','a == Option<Box<u32>>::None implies result == 0u32')
r('string','pub fn f(mut a: String, y: String) -> usize { a = y; let q = &a; q.len() }','(a: String, y: String) -> usize','result == old(y.len())','result == old(a.len())')
RS='Result<u32, u8>'
r('result',f'pub fn f(mut a: {RS}, y: {RS}) -> {RS} {{ a = y; let q = &a; *q }}',f'(a: {RS}, y: {RS}) -> {RS}','result == y','result == a')
r('slice',"pub fn f<'s>(mut a: &'s [u32], y: &'s [u32]) -> usize { a = y; let q = &a; q.len() }",'(a: &[u32], y: &[u32]) -> usize','result == y.len()','result == a.len()')
r('option slice',"pub fn f(mut a: Option<&u32>, y: Option<&u32>) -> bool { a = y; match &a { Some(_) => true, None => false } }",'(a: Option<&u32>, y: Option<&u32>) -> bool','y == Option<&u32>::None implies !result','a == Option<&u32>::None implies !result')
r('struct field',f'{ST} pub fn f(mut a: St, y: {O}) -> {O} {{ a.e = y; let q = &a; q.e }}',f'(a: a::St, y: {O}) -> {O}','result == y','result == a.e')
r('struct field borrow',f'{ST} pub fn f(mut a: St, y: {O}) -> {O} {{ a.e = y; let q = &a.e; *q }}',f'(a: a::St, y: {O}) -> {O}','result == y','result == a.e')
r('struct whole',f'{ST} pub fn f(mut a: St, y: St) -> {O} {{ a = y; let q = &a; q.e }}',f'(a: a::St, y: a::St) -> {O}','result == y.e','result == a.e')
r('tuple',f'pub fn f(mut a: (u32, u32), y: (u32, u32)) -> u32 {{ a = y; let q = &a; q.0 }}','(a: (u32, u32), y: (u32, u32)) -> u32','result == y.0','result == a.0')
r('u32','pub fn f(mut a: u32, y: u32) -> u32 { a = y; let q = &a; *q }','(a: u32, y: u32) -> u32','result == y','result == a')
r('u128','pub fn f(mut a: u128, y: u128) -> u128 { a = y; let q = &a; *q }','(a: u128, y: u128) -> u128','result == y','result == a')
r('box assign out',f'{H} -> {O} {{ let p = &mut a; *p = None; a = y; let r = &mut a; let o = *r; *r = None; o }}',f'{A} -> {O}','result == y','result == a')
r('nested option','pub fn f(mut a: Option<Option<u32>>, y: Option<Option<u32>>) -> Option<Option<u32>> { a = y; let q = &a; *q }','(a: Option<Option<u32>>, y: Option<Option<u32>>) -> Option<Option<u32>>','result == y','result == a')
r('loop',f'pub fn f(mut a: {O}, y: {O}, n: u32) -> {O} {{ let mut i = 0u32; while i < n {{ a = y; i += 1; }} let q = &a; *q }}',f'(a: {O}, y: {O}, n: u32) -> {O}','n > 0u32 implies result == y','result == a',proof='step_until(loop(0).entry); loop invariant i <= n; loop invariant i > 0u32 implies a == y; loop decreases n - i;')
r('loop borrow',f'pub fn f(mut a: {O}, y: {O}, n: u32) -> {O} {{ let mut i = 0u32; let mut last = None; while i < n {{ a = y; let q = &a; last = *q; i += 1; }} last }}',f'(a: {O}, y: {O}, n: u32) -> {O}','n == 0u32 implies result == Option<u32>::None','n == 1u32 implies result == a')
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
