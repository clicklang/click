import sys
from lib import *
b=sys.argv[1]
def r(*a): run(*a,b=b)
D="pub struct W { v: Vec<u32> }\n"; O="pub struct W { v: Option<Vec<u32>> }\n"
def p(n,src,sig,cF,cT,pf=''):
    r(n+'_F',src,['g'],'fn m::g%s { %s }%s\n'%(sig,cF,pf),'FALSE'); r(n+'_T',src,['g'],'fn m::g%s { %s }%s\n'%(sig,cT,pf),'true')
V='(v: Vec<u32>)'; F='owns Vec<u32>(v); ensures 0 == 0;'; T='consumes Vec<u32>(v);'
p('ex',D+"pub fn g(v: Vec<u32>) { let w = W { v }; drop(w); }",V,F,T)
p('full',D+"pub fn g(v: Vec<u32>) { let w = W { v }; std::mem::drop(w); }",V,F,T)
p('arm',D+"pub fn g(v: Vec<u32>, e: bool) { let w = W { v }; if e { drop(w); } }",'(v: Vec<u32>, e: bool)',F,T)
p('byv',D+"pub fn g(w: W) { drop(w); }",'(w: m::W)','owns Vec<u32>(w.v); ensures 0 == 0;','consumes Vec<u32>(w.v);')
p('box',D+"pub fn g(v: Vec<u32>) { let w = Box::new(W { v }); drop(w); }",V,F,T)
p('tmp',D+"pub fn g(v: Vec<u32>) { drop(W { v }); }",V,F,T)
p('opt',O+"pub fn g(v: Vec<u32>) { let w = W { v: Some(v) }; drop(w); }",V,F,T,' by { fold(Option<Vec<u32>>(Option<Vec<u32>>::Some(v))); }')
p('gen',"pub struct G<T> { v: T }\npub fn g<T>(x: T) { let w = G { v: x }; drop(w); }",'<T>(x: T)','owns T(x); ensures 0 == 0;','consumes T(x);')
p('glue',"pub struct W { b: Box<u32>, v: Vec<u32> }\npub fn g(b: Box<u32>, v: Vec<u32>) { let w = W { b, v }; drop(w); }",'(b: Box<u32>, v: Vec<u32>)','consumes Box<u32>(b); owns Vec<u32>(v); ensures 0 == 0;','consumes Box<u32>(b); consumes Vec<u32>(v);')
r('scal',"pub struct P { n: u32 }\npub fn g(n: u32) { let w = P { n }; drop(w); }",['g'],'fn m::g(n: u32) { ensures 0 == 0; }\n','true')
