import sys
from lib import *
b=sys.argv[1]
def r(*a): run(*a,b=b)
DI="pub fn discard<T>(x: T) {}\n"; D='fn m::discard<T>(x: T) { ensures 0 == 0; }\n'
FO='by { step_until(mem::drop.entry); fold(Option<Vec<u32>>(Option<Vec<u32>>::Some(v))); step_until(function.exit); close(); }\n'
FO2='by { step(); step(); step(); step(); step(); step(); fold(Option<Vec<u32>>(Option<Vec<u32>>::Some(v))); step_until(function.exit); close(); }\n'
OV="pub struct W { v: Option<Vec<u32>> }\n"; G="pub struct C<T> { value: T }\n"
q='consumes Vec<u32>(v); ensures 0 == 0;'
r('opt_T2',OV+"pub fn g(v: Vec<u32>) { let w = W { v: Some(v) }; }",['g'],'fn m::g(v: Vec<u32>) { %s } '%q+FO2,'true')
r('geno_T',G+"pub fn g(v: Vec<u32>) { let w = C { value: Some(v) }; }",['g'],'fn m::g(v: Vec<u32>) { %s }\n'%q,'true')
r('geno_T2',G+"pub fn g(v: Vec<u32>) { let w = C { value: Some(v) }; }",['g'],'fn m::g(v: Vec<u32>) { %s } '%q+FO2,'true')
P2="pub struct P { a: Vec<u32>, b: Vec<u32> }\n"
r('part_T',P2+"pub fn h(p: P) -> Vec<u32> { p.a }",['h'],'fn m::h(p: m::P) -> Vec<u32> { ensures result == old(p.a); }\n','true')
r('part_F',P2+"pub fn h(p: P) -> Vec<u32> { p.a }",['h'],'fn m::h(p: m::P) -> Vec<u32> { consumes Vec<u32>(p.a); owns Vec<u32>(p.b); produces Vec<u32>(result); ensures result == old(p.a); }\n','FALSE')
r('two_T',P2+"pub fn h(p: P) { }",['h'],'fn m::h(p: m::P) { ensures 0 == 0; }\n','true')
r('two_F',P2+"pub fn h(p: P) { }",['h'],'fn m::h(p: m::P) { consumes Vec<u32>(p.a); owns Vec<u32>(p.b); ensures 0 == 0; }\n','FALSE')
V="pub struct W { v: Vec<u32> }\n"
r('bx_T',V+"pub fn g(v: Vec<u32>) { let b = Box::new(W { v }); }",['g'],'fn m::g(v: Vec<u32>) { %s }\n'%q,'true')
r('bx_F',V+"pub fn g(v: Vec<u32>) { let b = Box::new(W { v }); }",['g'],'fn m::g(v: Vec<u32>) { owns Vec<u32>(v); ensures 0 == 0; }\n','FALSE')
r('re_T',V+"pub fn g(a: Vec<u32>, b: Vec<u32>) -> W { let mut w = W { v: a }; w = W { v: b }; w }",['g'],'fn m::g(a: Vec<u32>, b: Vec<u32>) -> m::W { ensures result.v == b; }\n','true')
r('re_F',V+"pub fn g(a: Vec<u32>, b: Vec<u32>) -> W { let mut w = W { v: a }; w = W { v: b }; w }",['g'],'fn m::g(a: Vec<u32>, b: Vec<u32>) -> m::W { owns Vec<u32>(a); consumes Vec<u32>(b); produces Vec<u32>(result.v); ensures result.v == b; }\n','FALSE')
r('rr_T',V+"pub fn g(w: &mut W, b: Vec<u32>) { *w = W { v: b }; }",['g'],'fn m::g(w: &mut m::W, b: Vec<u32>) { owns w.v; consumes Vec<u32>(w.v); consumes Vec<u32>(b); produces Vec<u32>(w.v); ensures w.v == b; }\n','true')
r('rr_F',V+"pub fn g(w: &mut W, b: Vec<u32>) { *w = W { v: b }; }",['g'],'fn m::g(w: &mut m::W, b: Vec<u32>) { owns w.v; owns Vec<u32>(old(w.v)); consumes Vec<u32>(b); produces Vec<u32>(w.v); ensures w.v == b; }\n','FALSE')
r('cond_T',V+"pub fn g(v: Vec<u32>, c: bool) -> u32 { let w = W { v }; if c { drop(w); 1 } else { 2 } }",['g'],'fn m::g(v: Vec<u32>, c: bool) -> u32 { consumes Vec<u32>(v); ensures result >= 1; }\n','true')
r('cond_F',V+"pub fn g(v: Vec<u32>, c: bool) -> u32 { let w = W { v }; if c { drop(w); 1 } else { 2 } }",['g'],'fn m::g(v: Vec<u32>, c: bool) -> u32 { owns Vec<u32>(v); ensures result >= 1; }\n','FALSE')
r('scal',"pub struct N { a: u32, b: u32 }\n"+DI+"pub fn h(n: N) -> u32 { let x = n.a; discard(n); x }",['h'],D+'fn m::h(n: m::N) -> u32 { ensures result == old(n.a); }\n','true')
r('rv_T',"pub struct W { v: Result<Vec<u32>, u32> }\npub fn h(w: W) { }",['h'],'fn m::h(w: m::W) { ensures 0 == 0; }\n','true')
