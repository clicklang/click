import os,json
B='/tmp/claude-0/s/559362094638/scratchpad/p3/83rs/'
RES='resource slot(z: *mut *const i32) { owns *z; views **z; }\nresource pair(p: *mut i32, q: *mut i32) { owns *p; views *q; }\nresource hold(h: *mut a::H) { owns h.q; views *h.q; }\n'
def p(n,k,rs,ck,res=RES,roots=('f',)):
    d=B+k+'_'+n; os.makedirs(d,exist_ok=True)
    open(d+'/a.rs','w').write('pub struct H { pub q: *const i32 }\n'+rs)
    open(d+'/p.click','w').write('verifying "a.rs";\n'+res+ck)
    json.dump({"units":{"a":{"language":"rust","sources":{"a.rs":{}},"crate":{"name":"a","edition":"2021","features":[],"roots":["a::"+r for r in roots],"files":["a.rs"]}}}},open(d+'/click.project.json','w'))
T='by { %sunfold(slot(z)); %sfold(slot(z)); step_until(function.exit); close(); }\n'
for i in range(3):
  for j in range(1,4):
    a='step(); '*i; b='step(); '*j
    p('loc%d%d'%(i,j),'F','pub unsafe fn f(z: *mut *const i32) { let x: i32 = 3; *z = &x as *const i32; }\n','fn a::f(z: *mut *const i32) { owns slot(z); ensures 1 == 1; } '+T%(a,b))
    p('mloc%d%d'%(i,j),'F','pub unsafe fn f(z: *mut *const i32) { let mut x: i32 = 3; x = 4; *z = &x as *const i32; }\n','fn a::f(z: *mut *const i32) { owns slot(z); ensures 1 == 1; } '+T%(a,b))
    p('hold%d%d'%(i,j),'F','pub unsafe fn f(h: *mut H) { let x: i32 = 3; (*h).q = &x; }\n','fn a::f(h: *mut a::H) { owns hold(h); ensures 1 == 1; } '+(T%(a,b)).replace('slot(z)','hold(h)'))
    p('holdr%d%d'%(i,j),'F','pub fn f(h: &mut H) { let x: i32 = 3; h.q = &x; }\n','fn a::f(h: &mut a::H) { owns hold(h); ensures 1 == 1; } '+(T%(a,b)).replace('slot(z)','hold(h)'))
G='pub unsafe fn get(p: *mut i32, q: *mut i32) -> i32 { *q }\n'; GC='fn a::get(p: *mut i32, q: *mut i32) -> i32 { owns pair(p, q); ensures result == old(*q); } by { unfold(pair(p, q)); step_until(function.exit); fold(pair(p, q)); close(); }\n'
for i in range(1,4):
    a='step(); '*i
    p('own%d'%i,'F',G+'pub unsafe fn f(p: *mut i32, q: *mut i32) -> i32 { *q = 0; *q = 7; get(p, q) }\n',GC+'fn a::f(p: *mut i32, q: *mut i32) -> i32 { owns *p; owns *q; ensures result == 0; } by { %sfold(pair(p, q)); step(); step_until(function.exit); unfold(pair(p, q)); close(); }\n'%a)
    p('ownt%d'%i,'F',G+'pub unsafe fn f(p: *mut i32, q: *mut i32) -> i32 { *q = 0; *q = 7; get(p, q) }\n',GC+'fn a::f(p: *mut i32, q: *mut i32) -> i32 { owns *p; owns *q; ensures result == 7; } by { %sfold(pair(p, q)); step_until(function.exit); unfold(pair(p, q)); close(); }\n'%a)
    p('ownr%d'%i,'F',G+'pub fn f(p: &mut i32, q: &mut i32) -> i32 { *q = 0; *q = 7; unsafe { get(p, q) } }\n',GC+'fn a::f(p: &mut i32, q: &mut i32) -> i32 { owns *p; owns *q; ensures result == 0; } by { %sfold(pair(p, q)); step(); step_until(function.exit); unfold(pair(p, q)); close(); }\n'%a)
p('view','T',G+'pub unsafe fn f(p: *mut i32, q: *mut i32) -> i32 { get(p, q) }\n',GC+'fn a::f(p: *mut i32, q: *mut i32) -> i32 { owns pair(p, q); ensures result == old(*q); }\n')
p('viewr','T','pub unsafe fn get(p: *mut i32, q: *mut i32) -> i32 { *q }\n',GC,roots=('get',))
