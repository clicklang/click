import sys,json,os,shutil,subprocess
from lib import *
b=sys.argv[1]
def r(*a): run(*a,b=b)
def single(n,rs,cl,claim):
    d=f'{S}/dv/{n}'; shutil.rmtree(d,ignore_errors=True); os.makedirs(d)
    open(d+'/m.rs','w').write(rs); open(d+'/m.click','w').write('verifying "m.rs";\n'+cl)
    json.dump({"units":{"v":{"language":"rust","sources":{"m.rs":{}}}}},open(d+'/click.project.json','w'))
    q=subprocess.run([f'{S}/{b}','capture'],cwd=d,capture_output=True,text=True)
    if q.returncode: print(f'{n:14} CAPTURE',' '.join((q.stdout+q.stderr).split())[:300]); return
    q=subprocess.run([f'{S}/{b}','verify','m.click'],cwd=d,capture_output=True,text=True)
    print(f'{n:14} {claim}','ACCEPTED' if q.returncode==0 else 'refused','' if q.returncode==0 else ' '.join((q.stdout+q.stderr).split())[:300],flush=True)
OW='owns Vec<u32>(v); ensures 0 == 0;'; CO='consumes Vec<u32>(v); ensures 0 == 0;'
def p(n,decl,mk,t='Vec<u32>'):
    for s,c,k in (('F',OW,'FALSE'),('T',CO,'true')):
        r(n+'_'+s,decl+"\npub fn g(v: %s) { let w = %s; }"%(t,mk),['g'],'fn m::g(v: %s) { %s }\n'%(t,c.replace('Vec<u32>',t)),k)
p('vv',"pub struct W { v: Vec<Vec<u32>> }",'W { v: v }','Vec<Vec<u32>>')
p('vobv',"pub struct W { v: Vec<Option<Box<u32>>> }",'W { v: v }','Vec<Option<Box<u32>>>')
p('tup',"",'(v, 1u32)'); p('arr',"",'[v]'); p('sarr',"pub struct W { v: [Vec<u32>; 1] }",'W { v: [v] }')
p('nest',"pub struct I { v: Vec<u32> } pub struct W { i: I }",'W { i: I { v } }')
p('str',"pub struct W { v: String }",'W { v: v }','String'); p('rc',"pub struct W { v: std::rc::Rc<u32> }",'W { v: v }','std::rc::Rc<u32>')
p('dq',"pub struct W { v: std::collections::VecDeque<u32> }",'W { v: v }','std::collections::VecDeque<u32>')
p('res',"pub struct W { v: Result<u32, Vec<u32>> }",'W { v: Err(v) }')
p('gp',"pub struct W<T> { v: T, n: u32 }",'W { v: v, n: 1 }')
p('refs',"pub struct W<'a> { r: &'a u32, v: Vec<u32> }\npub static Q: u32 = 1;",'W { r: &Q, v }')
p('tupst',"pub struct W(Vec<u32>);",'W(v)')
p('clos',"",'move || v.len()')
p('forget',"",'std::mem::ManuallyDrop::new(v)')
single('sf',"pub struct W { v: Vec<u32> }\npub fn g(v: Vec<u32>) { let w = W { v }; }",'fn g(v: Vec<u32>) { %s }\n'%OW,'FALSE')
single('sft',"pub struct W { v: Vec<u32> }\npub fn g(v: Vec<u32>) { let w = W { v }; }",'fn g(v: Vec<u32>) { %s }\n'%CO,'true')
single('sfp',"pub struct W { v: Vec<u32> }\npub fn g(w: W) { }",'fn g(w: W) { owns Vec<u32>(w.v); ensures 0 == 0; }\n','FALSE')
single('sfpt',"pub struct W { v: Vec<u32> }\npub fn g(w: W) { }",'fn g(w: W) { ensures 0 == 0; }\n','true')
single('en',"pub enum E { A(Vec<u32>), B }\npub fn g(v: Vec<u32>) { let w = E::A(v); }",'fn g(v: Vec<u32>) { %s }\n'%OW,'FALSE')
single('ent',"pub enum E { A(Vec<u32>), B }\npub fn g(v: Vec<u32>) { let w = E::A(v); }",'fn g(v: Vec<u32>) { %s }\n'%CO,'true')
single('enb',"pub enum E { A(Box<u32>), B }\npub fn g(v: Box<u32>) { let w = E::A(v); }",'fn g(v: Box<u32>) { owns Box<u32>(v); ensures 0 == 0; }\n','FALSE')
