s=open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_83rs.py').read().split("T='by")[0].replace('83rs/','83ru/'); exec(s)
RES='resource only(q: *const i32) { views *q; }\n'
for n,b in dict(c='let x: i32 = 3; &x',cc='let x: i32 = 3; &x as *const i32',cr='let x: i32 = 3; &raw const x',m='let mut x: i32 = 3; x = 4; &x',ref='let x: i32 = 3; let r = &x; r',core='let x: i32 = 3; core::ptr::addr_of!(x)').items():
  for j in range(0,4):
    p('%s%d'%(n,j),'F','pub fn f() -> *const i32 { %s }\n'%b,'fn a::f() -> *const i32 { produces only(result); ensures 1 == 1; } by { %sstep_until(function.exit); fold(only(result)); close(); }\n'%('step(); '*j),RES)
p('stat','T','pub fn f() -> *const i32 { let r: &\'static i32 = &3; r }\n','fn a::f() -> *const i32 { produces only(result); ensures 1 == 1; } by { step_until(function.exit); fold(only(result)); close(); }\n',RES)
