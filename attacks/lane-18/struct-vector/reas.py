import sys
from lib import *
b=sys.argv[1]
def r(*a): run(*a,b=b)
O="pub struct W { v: Option<Vec<u32>> }\n"; V='Option<Vec<u32>>'
src=O+"pub fn g(a: Vec<u32>, b: Vec<u32>) { let mut w = W { v: Some(a) }; w = W { v: Some(b) }; }"
sig='(a: Vec<u32>, b: Vec<u32>)'; T='consumes Vec<u32>(a); consumes Vec<u32>(b);'
f=lambda x:f'fold({V}({V}::Some({x})));'
r('re_0',src,['g'],f'fn m::g{sig} {{ {T} }}\n','true, no fold')
r('re_1',src,['g'],f'fn m::g{sig} {{ {T} }} by {{ {f("a")} }}\n','true, one fold')
r('re_2',src,['g'],f'fn m::g{sig} {{ {T} }} by {{ {f("a")} {f("b")} }}\n','true, two folds')
r('re_F',src,['g'],f'fn m::g{sig} {{ owns Vec<u32>(a); consumes Vec<u32>(b); }} by {{ {f("a")} {f("b")} }}\n','FALSE')
ed=O+"pub fn g(v: Vec<u32>) { let w = W { v: Some(v) }; drop(w); }"
r('ed_0',ed,['g'],'fn m::g(v: Vec<u32>) { consumes Vec<u32>(v); }\n','true, no fold')
