import sys
from lib import *
b=sys.argv[1]
V="pub struct W { v: Vec<u32> }\n"; DI="pub fn discard<T>(x: T) {}\n"; D='fn m::discard<T>(x: T) { ensures 0 == 0; }\n'
def r(*a): run(*a,b=b)
O='owns Vec<u32>(w.v); ensures 0 == 0;'; C='consumes Vec<u32>(w.v); ensures 0 == 0;'
r('v_T',V+"pub fn h(w: W) { }",['h'],'fn m::h(w: m::W) { %s }\n'%C,'true')
r('v_T2',V+"pub fn h(w: W) { }",['h'],'fn m::h(w: m::W) { consumes m::W(w); ensures 0 == 0; }\n','true')
r('v_T3',V+"pub fn h(w: W) { }",['h'],'fn m::h(w: m::W) { ensures 0 == 0; }\n','true')
r('v_F',V+"pub fn h(w: W) { }",['h'],'fn m::h(w: m::W) { %s }\n'%O,'FALSE')
r('v_F2',V+"pub fn h(w: W) { }",['h'],'fn m::h(w: m::W) { owns m::W(w); ensures 0 == 0; }\n','FALSE')
r('v_G',V+DI+"pub fn h(w: W) { discard(w); }",['h'],D+'fn m::h(w: m::W) { %s }\n'%O,'FALSE')
r('v_GT',V+DI+"pub fn h(w: W) { discard(w); }",['h'],D+'fn m::h(w: m::W) { %s }\n'%C,'true')
r('loc_F',V+"pub fn g(v: Vec<u32>) { let w = W { v }; }",['g'],'fn m::g(v: Vec<u32>) { owns Vec<u32>(v); ensures 0 == 0; }\n','FALSE')
r('loc_T',V+"pub fn g(v: Vec<u32>) { let w = W { v }; }",['g'],'fn m::g(v: Vec<u32>) { consumes Vec<u32>(v); ensures 0 == 0; }\n','true')
r('new_T',V+"pub fn g(x: u32) -> u32 { let w = W { v: Vec::new() }; x }",['g'],'fn m::g(x: u32) -> u32 { ensures result == x; }\n','true')
r('use_T',V+"pub fn g(x: u32) -> usize { let mut w = W { v: Vec::new() }; w.v.push(x); w.v.len() }",['g'],'fn m::g(x: u32) -> usize { ensures result == 1u64; }\n','true')
r('mv',V+"pub fn h(w: W) -> Vec<u32> { w.v }",['h'],'fn m::h(w: m::W) -> Vec<u32> { consumes Vec<u32>(w.v); ensures result == old(w.v); }\n','true')
r('mvd',V+"pub fn h(w: W) -> Vec<u32> { let W { v } = w; v }",['h'],'fn m::h(w: m::W) -> Vec<u32> { ensures result == old(w.v); }\n','true')
r('ret',V+"pub fn h(v: Vec<u32>) -> W { W { v } }",['h'],'fn m::h(v: Vec<u32>) -> m::W { ensures result.v == v; }\n','true')
r('ctl',"pub struct W { v: Vec<u32>, n: u32 }\npub fn h(w: &mut W, x: u32) { w.v.push(x); w.n = 1; }",['h'],'fn m::h(w: &mut m::W, x: u32) { owns w.v; owns w.n; consumes Vec<u32>(w.v); produces Vec<u32>(w.v); requires w.v.len() < 5u64; ensures w.v.len() == old(w.v.len()) + 1; }\n','true')
OV="pub struct W { v: Option<Vec<u32>> }\n"
r('opt_F',OV+"pub fn g(v: Vec<u32>) { let w = W { v: Some(v) }; }",['g'],'fn m::g(v: Vec<u32>) { owns Vec<u32>(v); ensures 0 == 0; }\n','FALSE')
r('opt_T',OV+"pub fn g(v: Vec<u32>) { let w = W { v: Some(v) }; }",['g'],'fn m::g(v: Vec<u32>) { consumes Vec<u32>(v); ensures 0 == 0; }\n','true')
DR="impl Drop for W { fn drop(&mut self) {} }\n"
r('drp_F',V+DR+"pub fn g(v: Vec<u32>) { let w = W { v }; }",['g'],'impl Drop for m::W { fn drop(&mut self) { ensures 0 == 0; } }\nfn m::g(v: Vec<u32>) { owns Vec<u32>(v); ensures 0 == 0; }\n','FALSE')
BX="pub struct W { b: Box<u32>, v: Vec<u32> }\n"
GL='impl Destruct for m::W { fn drop_glue(&mut self) { owns self.b; owns self.v; consumes Box<u32>(self.b); %s Vec<u32>(self.v); ensures 0 == 0; } }\n'
r('mix_F',BX+"pub fn g(v: Vec<u32>) { let w = W { b: Box::new(1), v }; }",['g'],GL%'owns'+'fn m::g(v: Vec<u32>) { owns Vec<u32>(v); ensures 0 == 0; }\n','FALSE')
r('mix_T',BX+"pub fn g(v: Vec<u32>) { let w = W { b: Box::new(1), v }; }",['g'],GL%'consumes'+'fn m::g(v: Vec<u32>) { consumes Vec<u32>(v); ensures 0 == 0; }\n','true')
G="pub struct C<T> { value: T }\n"
r('gen_T',G+"pub fn g(v: Vec<u32>) { let w = C { value: v }; }",['g'],'fn m::g(v: Vec<u32>) { consumes Vec<u32>(v); ensures 0 == 0; }\n','true')
r('gen_F',G+"pub fn g(v: Vec<u32>) { let w = C { value: v }; }",['g'],'fn m::g(v: Vec<u32>) { owns Vec<u32>(v); ensures 0 == 0; }\n','FALSE')
r('geno_T',G+"pub fn g(v: Vec<u32>) { let w = C { value: Some(v) }; }",['g'],'fn m::g(v: Vec<u32>) { consumes Vec<u32>(v); ensures 0 == 0; }\n','true')
r('geno_T2',G+"pub fn g(v: Vec<u32>) { let w = C { value: Some(v) }; }",['g'],'fn m::g(v: Vec<u32>) { consumes Vec<u32>(v); ensures 0 == 0; } by { step_until(statement(0).exit); fold(Option<Vec<u32>>(Option<Vec<u32>>::Some(v))); step_until(function.exit); close(); }\n','true')
r('opt_T2',OV+"pub fn g(v: Vec<u32>) { let w = W { v: Some(v) }; }",['g'],'fn m::g(v: Vec<u32>) { consumes Vec<u32>(v); ensures 0 == 0; } by { step_until(statement(0).exit); fold(Option<Vec<u32>>(Option<Vec<u32>>::Some(v))); step_until(function.exit); close(); }\n','true')
r('optl_T',"pub fn g(v: Vec<u32>) { let w = Some(v); }",['g'],'fn m::g(v: Vec<u32>) { consumes Vec<u32>(v); ensures 0 == 0; }\n','true')
r('gen_GF',V+DI+"pub fn g(v: Vec<u32>) { discard(W { v }); }",['g'],D+'fn m::g(v: Vec<u32>) { owns Vec<u32>(v); ensures 0 == 0; }\n','FALSE')
r('gen_GT',V+DI+"pub fn g(v: Vec<u32>) { discard(W { v }); }",['g'],D+'fn m::g(v: Vec<u32>) { consumes Vec<u32>(v); ensures 0 == 0; }\n','true')
