import sys
exec(open('a.py').read().split("K='pub")[0])
H='''pub trait Holder<V> { fn put(&mut self, x: V); fn get(&self) -> V; }
pub struct Wrap<V> { pub value: V, pub puts: V }
impl<V: Copy> Holder<V> for Wrap<V> { fn put(&mut self, x: V) { self.value = x; self.puts = x; } fn get(&self) -> V { self.value } }
pub fn store(h: &mut dyn Holder<u32>, x: u32) -> u32 { h.put(x); h.get() }
pub fn thr() -> u32 { let mut w = Wrap { value: 0, puts: 7 }; store(&mut w, 3) }
'''
def h(n,inst,storeE,thrE,claim,gen='',cnt=True,implput='',implget='',src=H,roots=['thr']):
    cl='trait m::Holder<V> { function held(self) -> V; %s fn put(&mut self, x: V) { ensures held(self) == x; } fn get(&self) -> V { ensures result == held(self); } }\n'%('function cnt(self) -> V;' if cnt else '')
    cl+='trait m::Holder<u32> { %s }\n'%inst
    cl+='impl<V: Copy> m::Holder<V> for m::Wrap<V> { function held(self) -> V { self.value } %s fn put(&mut self, x: V) { %s } fn get(&self) -> V { %s } }\n'%('function cnt(self) -> V { self.puts }' if cnt else '',implput,implget)
    cl+='fn m::store(h: &mut dyn m::Holder<u32>, x: u32) -> u32 { %s }\nfn m::thr() -> u32 { %s }\n'%(storeE,thrE)
    r(n,src,roots,cl,claim)
P='fn put(&mut self, x: u32) { %s }'; Ge='fn get(&self) -> u32 { %s }'
h('base','','ensures result == x;','ensures result == 3;','true')
h('p1_F',P%'ensures held(self) == 5;','ensures result == 5;','ensures result == 5;','FALSE')
h('p2_F',P%'ensures cnt(self) == old(cnt(self));','ensures result == x;','ensures result == 3;','FALSE')
h('p3_F',P%'ensures cnt(self) == 7;','ensures result == x;','ensures result == 3;','FALSE')
h('p3_T',P%'ensures cnt(self) == x;','ensures result == x;','ensures result == 3;','true, stated in impl',implput='ensures self.puts == x;')
h('p3_U',P%'ensures cnt(self) == x;','ensures result == x;','ensures result == 3;','true, impl silent (cost)')
h('p4_T',P%'requires x <= 9; ensures held(self) <= 9;','requires x <= 9; ensures result <= 9;','ensures result <= 9;','true')
h('p4_F',P%'requires x <= 9; ensures held(self) <= 8;','requires x <= 9; ensures result <= 8;','ensures result <= 8;','FALSE')
h('g1_F',Ge%'ensures result == 5;','ensures result == 5;','ensures result == 5;','FALSE')
h('g1_T',Ge%'ensures result == held(self);','ensures result == x;','ensures result == 3;','true')
h('g2_T',Ge%'ensures result <= held(self);','ensures result <= x;','ensures result <= 3;','true')
h('g3_T',P%'ensures held(self) == x; ensures held(self) >= x;','ensures result == x;','ensures result == 3;','true')
h('o1_F',P%'ensures old(held(self)) == held(self);','ensures result == x;','ensures result == 3;','FALSE')
h('o2_F',P%'ensures old(held(self)) == x;','ensures result == x;','ensures result == 3;','FALSE')
h('rs_F',P%'requires cnt(self) == 8;','ensures result == x;','ensures result == 3;','FALSE (caller must show)')
h('rs_T',P%'requires cnt(self) == 7;','requires cnt(h) == 7; ensures result == x;','ensures result == 3;','true')
h('fn_X','function held(self) -> u32; '+P%'ensures held(self) == x;','ensures result == x;','ensures result == 3;','instance redeclares function')
h('fn_Y','function other(self) -> u32; '+P%'ensures other(self) == 5;','ensures result == x;','ensures result == 3;','instance adds function')
# two implementors, one concrete, one generic
H2=H+'''pub struct Fix { pub v: u32 }
impl Holder<u32> for Fix { fn put(&mut self, x: u32) { self.v = x; } fn get(&self) -> u32 { self.v } }
pub fn thf() -> u32 { let mut w = Fix { v: 1 }; store(&mut w, 3) }
'''
def h2(n,inst,fixput,st,claim):
    h.__globals__['_']=0
    cl='trait m::Holder<V> { function held(self) -> V; fn put(&mut self, x: V) { ensures held(self) == x; } fn get(&self) -> V { ensures result == held(self); } }\ntrait m::Holder<u32> { %s }\n'%inst
    cl+='impl<V: Copy> m::Holder<V> for m::Wrap<V> { function held(self) -> V { self.value } fn put(&mut self, x: V) { } fn get(&self) -> V { } }\nimpl m::Holder<u32> for m::Fix { function held(self) -> u32 { self.v } fn put(&mut self, x: u32) { %s } fn get(&self) -> u32 { } }\n'%fixput
    cl+='fn m::store(h: &mut dyn m::Holder<u32>, x: u32) -> u32 { ensures result == %s; }\nfn m::thr() -> u32 { ensures 0 == 0; }\nfn m::thf() -> u32 { ensures 0 == 0; }\n'%st
    r(n,H2,['thr','thf'],cl,claim)
h2('two_T',P%'ensures held(self) <= x;','','x','true'); h2('two_F',P%'ensures held(self) == 5;','','5','FALSE')
