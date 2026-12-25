# usage: overwrite.py /path/to/click...  (absolute paths)
import subprocess,json,os,sys
import tempfile; os.chdir(tempfile.mkdtemp())
O='Option<T>'
open('a.rs','w').write('''
pub fn take<T: Copy>(p: &mut Option<T>) { }
pub fn put<T: Copy>(p: &mut Option<T>, y: Option<T>) { *p = y; }
pub fn get<T: Copy>(p: &Option<T>) -> u32 { 7 }
pub fn b1<T: Copy>(mut a: Option<T>, y: Option<T>) -> u32 { take(&mut a); a = y; get(&a) }
pub fn b2<T: Copy>(mut a: Option<T>, y: Option<T>) -> u32 { take(&mut a); let p = &mut a; *p = y; get(&a) }
pub fn b3<T: Copy>(mut a: Option<T>, y: Option<T>) -> u32 { take(&mut a); put(&mut a, y); get(&a) }
pub fn b4<T: Copy>(mut a: Option<T>, y: Option<T>) -> u32 { take(&mut a); get(&a) }
pub fn b5<T: Copy>(mut a: Option<T>, y: Option<T>, c: bool) -> u32 { take(&mut a); if c { a = y; } get(&a) }
pub fn b6<T: Copy>(mut a: Option<T>, y: Option<T>, c: bool) -> u32 { take(&mut a); if c { a = y; } else { a = y; } get(&a) }
pub fn b7<T: Copy>(mut a: Option<T>, mut b: Option<T>) -> u32 { take(&mut a); get(&b) }
pub fn b8<T: Copy>(mut a: Option<T>, y: Option<T>) -> u32 { take(&mut a); a = y; take(&mut a); get(&a) }
''')
names='take put get b1 b2 b3 b4 b5 b6 b7 b8'.split()
json.dump({"units":{"a":{"language":"rust","sources":{"a.rs":{}},"crate":{"name":"a","edition":"2021","features":[],"roots":["a::"+n for n in names],"files":["a.rs"]}}}},open('click.project.json','w'))
want=dict(b1=1,b2=1,b3=1,b4=0,b5=0,b6=1,b7=1,b8=0)
B='(p as (uint8 *))'
for tk in ['consumes *p; produces uninitialized(*p);','owns *p;']:
  for pt in ['owns *p;','consumes uninitialized(*p); produces *p;']:
    for n,w in want.items():
      sig={'b7':f'(a: {O}, b: {O})'}.get(n, f'(a: {O}, y: {O}'+(', c: bool' if n in('b5','b6') else '')+')')
      l5=f'fn a::{n}<T>{sig} -> u32 {{ ensures result == 7u32; }}'
      open('a.click','w').write(f'verifying "a.rs";\nfn a::take<T>(p: &mut {O}) {{ {tk} }}\nfn a::put<T>(p: &mut {O}, y: {O}) {{ {pt} }}\nfn a::get<T>(p: &{O}) -> u32 {{ views *p; ensures result == 7u32; }}\n{l5}\n')
      res=[]
      for b in sys.argv[1:]:
        r=subprocess.run([b,'verify',f'a.click:5:{l5.index("ensures")+3}'],capture_output=True,text=True)
        o=[x.strip() for x in (r.stdout+r.stderr).split('\n') if x.strip() and 'refresh' not in x]
        res.append('V' if r.returncode==0 else 'r')
        if r.returncode: err=' '.join(o[2:5])[:150]
      sane='true' if (w or tk.startswith('owns')) else 'false'
      print(sane,n,'|',tk,'|',pt,res,'' if res[-1]=='V' else err)
