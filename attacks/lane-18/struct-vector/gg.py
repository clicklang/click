import sys
from lib import *
b=sys.argv[1]
def r(*a): run(*a,b=b)
DI="pub fn discard<T>(x: T) {}\n"; DC='fn m::discard<T>(x: T) { consumes T(x); }\n'
gB='impl Destruct for m::W {\n fn drop_glue(&mut self) { owns self.b; consumes Box<u32>(self.b); }\n}\n'
D="pub struct W { b: Box<u32> }\n"
def t(n,src,cl,claim,gl=gB+DC): r(n,D+DI+src,['g','discard'],gl+'fn m::g(b: Box<u32>) { %s }\n'%cl,claim)
for k,s in (('d','discard(W { b });'),('o','discard(Some(W { b }));'),('bx','discard(Box::new(W { b }));'),('vp','let mut v = Vec::new(); v.push(Box::new(W { b }));'),('ob','let o = Some(Box::new(W { b }));')):
    t(k+'_F','pub fn g(b: Box<u32>) { %s }'%s,'owns Box<u32>(b); ensures 0 == 0;','FALSE')
    t(k+'_T','pub fn g(b: Box<u32>) { %s }'%s,'consumes Box<u32>(b); ensures 0 == 0;','true')
# option methods with owners
def o(n,rs,sig,cl,claim,pf=''): r(n,DI+'pub fn g%s'%rs,['g','discard'],DC+'fn m::g%s { %s }%s\n'%(sig,cl,pf),claim)
V='Option<Vec<u32>>'
o('tk_T','(o: &mut %s) -> %s { o.take() }'%(V,V),'(o: &mut %s) -> %s'%(V,V),'ensures result == old(*o); ensures *o == %s::None;'%V,'true')
o('tk_F','(o: &mut %s) -> %s { o.take() }'%(V,V),'(o: &mut %s) -> %s'%(V,V),'ensures result == old(*o); ensures *o == old(*o);','FALSE')
o('rp_T','(o: &mut %s, v: Vec<u32>) -> %s { o.replace(v) }'%(V,V),'(o: &mut %s, v: Vec<u32>) -> %s'%(V,V),'ensures result == old(*o);','true')
o('rp_F','(o: &mut %s, v: Vec<u32>) -> %s { o.replace(v) }'%(V,V),'(o: &mut %s, v: Vec<u32>) -> %s'%(V,V),'owns *o; owns %s(*o); owns Vec<u32>(v); ensures 0 == 0;'%V,'FALSE')
o('as_T','(o: &mut %s, v: Vec<u32>) { *o = Some(v); }'%V,'(o: &mut %s, v: Vec<u32>)'%V,'ensures *o == %s::Some(v);'%V,'true')
o('as_F','(o: &mut %s, v: Vec<u32>) { *o = Some(v); }'%V,'(o: &mut %s, v: Vec<u32>)'%V,'owns *o; owns %s(*o); owns Vec<u32>(v); ensures 0 == 0;'%V,'FALSE')
o('as_G','(o: &mut %s, v: Vec<u32>) { *o = Some(v); }'%V,'(o: &mut %s, v: Vec<u32>)'%V,'owns *o; consumes Vec<u32>(v); owns %s(*o); produces %s(old(*o)); ensures 0 == 0;'%(V,V),'FALSE')
o('dt_F','(v: Vec<u32>) { let a = Some(v); discard(a); }','(v: Vec<u32>)','owns Vec<u32>(v); ensures 0 == 0;','FALSE')
o('dt_T','(v: Vec<u32>) { let a = Some(v); discard(a); }','(v: Vec<u32>)','consumes Vec<u32>(v);','true',' by { fold(%s(%s::Some(v))); step_until(function.exit); }'%(V,V))
o('uo_F','(a: %s, b: Vec<u32>) -> Vec<u32> { a.unwrap_or(b) }'%V,'(a: %s, b: Vec<u32>) -> Vec<u32>'%V,'consumes %s(a); owns Vec<u32>(b); produces Vec<u32>(result); ensures 0 == 0;'%V,'FALSE')
