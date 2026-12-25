import subprocess,json,os
import sys,tempfile; os.chdir(tempfile.mkdtemp()); BINS=sys.argv[1:]  # absolute paths
def go(ty,decl,wr,label,bins=None,W=None,extra='',take=None,end='get(&a)'):
    bins=bins or BINS; W=W or f'sizeof({ty})'
    B='(p as (uint8 *))'
    open('a.rs','w').write(f'''{decl}
pub fn take<T: Copy>(p: &mut {ty}) {{ }}
pub fn get<T: Copy>(p: &{ty}) -> u32 {{ 7 }}
pub fn d<T: Copy>(mut a: {ty}) -> u32 {{ take(&mut a); {wr} {end} }}
''')
    json.dump({"units":{"a":{"language":"rust","sources":{"a.rs":{}},"crate":{"name":"a","edition":"2021","features":[],"roots":["a::take","a::get","a::d"],"files":["a.rs"]}}}},open('click.project.json','w'))
    cty=ty.replace('P<T>','a::P<T>') if False else ty
    for c in ([take] if take else ['consumes *p; produces uninitialized(*p);',f'consumes *p; produces uninitialized({B}[0..{W}]);']):
        t=f'''verifying "a.rs";
fn a::take<T>(p: &mut {cty}) {{ {c} }}
fn a::get<T>(p: &{cty}) -> u32 {{ views *p; ensures result == 7u32; }}
fn a::d<T>(a: {cty}) -> u32 {{ {extra} ensures 0 == 0; }}
'''
        open('a.click','w').write(t)
        l=t.split('\n')[3]
        print('==',label,'|',wr,'|',c,extra)
        for b in bins:
            r=subprocess.run([b,'verify',f'a.click:4:{l.index("ensures")+3}'],capture_output=True,text=True)
            o=[x for x in (r.stdout+r.stderr).split('\n') if x.strip() and 'refresh' not in x]
            print('  ',b,'ACCEPTED' if r.returncode==0 else 'refused '+' | '.join(o[:5])[:330])
if __name__=='__main__':
    for wr in ['','a.0 = 1u64;']:
        go('(u64, T)','',wr,'tuple')
        go('(u64, Option<T>)','',wr,'tuple-opt')
        go('P<T>','#[derive(Clone, Copy)] pub struct P<T> { pub x: u64, pub y: T }',wr.replace('.0','.x'),'struct')
        go('P<T>','#[derive(Clone, Copy)] #[repr(C)] pub struct P<T> { pub x: u64, pub y: Option<T> }',wr.replace('.0','.x'),'struct-reprC')
    go('Option<T>','','let q = &mut a; if let Some(v) = q { let w = *v; *v = w; }','payload')
    go('(u64, T)','','let q = &mut a.0; *q = 1u64;','tuple field borrow')
