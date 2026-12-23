s=open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_83rs.py').read().split("T='by")[0].replace('83rs/','83rt/'); exec(s)
RES='resource pair(p: *mut i32, q: *mut i32) { owns *p; views *q; }\nresource only(q: *mut i32) { views *q; }\nresource cl(q: *mut i32) { owns *q; }\n'
for m,sg in (('m','p: &mut i32, q: &mut i32'),('s','p: &mut i32, q: &i32')):
  G='pub fn get(%s) -> i32 { *q }\n'%sg; am='q' if m=='m' else '&*q'
  GC='fn a::get(%s) -> i32 { owns pair(p, q); ensures result == old(*q); } by { unfold(pair(p, q)); step_until(function.exit); fold(pair(p, q)); close(); }\n'%sg
  GN='fn a::get(%s) -> i32 { ensures result == old(*q); }\n'%sg
  p('get'+m,'T',G,GC,RES,('get',)); p('getn'+m,'T',G,GN,RES,('get',))
  for i in range(0,5):
    a='step(); '*i
    for nm,body,res in (('w','*q = 0; *q = 7; get(p, q)',0),('w1','*q = 7; get(p, q)','old(*q)'),('nw','*p = 1; get(p, q)','old(*q)')):
      for h,(fo,un) in dict(d=('fold(pair(p, q));',''),c=('fold(cl(q)); observe(cl(q)); fold(pair(p, q)); unfold(cl(q));','')).items():
        p('%s%s%s%d'%(nm,h,m,i),'T' if nm=='nw' else 'F',G+'pub fn f(p: &mut i32, q: &mut i32) -> i32 { %s }\n'%body,GC+'fn a::f(p: &mut i32, q: &mut i32) -> i32 { owns *p; owns *q; ensures result == %s; } by { %s%s step_until(function.exit); unfold(pair(p, q)); close(); }\n'%(res,a,fo),RES)
