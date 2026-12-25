import sys
from lib import *
b=sys.argv[1]; only=sys.argv[2:] 
def r(n,rs,roots,cl,claim):
    if only and not any(n.startswith(o) for o in only): return
    run(n,rs,roots,cl,claim,b=b)
def pair(n,rs,roots,cl,false,true):
    r(n+'_F',rs,roots,cl.replace('@@',false),'FALSE'); r(n+'_T',rs,roots,cl.replace('@@',true),'true')
K='pub trait Keep<T> { fn keep(&self, x: T) -> T; }\npub struct Echo;\nimpl<T> Keep<T> for Echo { fn keep(&self, x: T) -> T { x } }\n'
def echo(ty,arg,claimF,claimT):
    n='ty_'+''.join(c for c in ty if c.isalnum())
    rs=K+f"pub fn obj(k: &dyn Keep<{ty}>, x: {ty}) -> {ty} {{ k.keep(x) }}\npub fn thr(x: {ty}) -> {ty} {{ let e = Echo; obj(&e, x) }}\npub fn bnd<Q: Keep<{ty}>>(k: &Q, x: {ty}) -> {ty} {{ k.keep(x) }}\npub fn thb(x: {ty}) -> {ty} {{ let e = Echo; bnd(&e, x) }}"
    cl=f"trait m::Keep<T> {{ fn keep(&self, x: T) -> T {{ ensures result == x; }} }}\ntrait m::Keep<{ty}> {{ fn keep(&self, x: {ty}) -> {ty} {{ ensures @@; }} }}\nimpl<T> m::Keep<T> for m::Echo {{ fn keep(&self, x: T) -> T {{ ensures result == x; }} }}\nfn m::obj(k: &dyn m::Keep<{ty}>, x: {ty}) -> {ty} {{ ensures @@; }}\nfn m::thr(x: {ty}) -> {ty} {{ ensures @@; }}\nfn m::bnd<Q: m::Keep<{ty}>>(k: &Q, x: {ty}) -> {ty} {{ ensures @@; }}\nfn m::thb(x: {ty}) -> {ty} {{ ensures @@; }}\n"
    pair(n,rs,['thr','thb'],cl,claimF,claimT)
echo('i32','','result == 5','result == x')
echo('bool','','result == true','result == x')
echo('char','','result != x','result == x')
echo('u128','','result == 5','result == x')
echo('f64','','result != x','result == x')
echo('usize','','result == 5u64','result == x')
echo('Option<u32>','','result == Option<u32>::None','result == x')
echo('Box<u32>','','result != x','result == x')
echo('Vec<u32>','','result != x','result == x')
echo('Result<u32, u32>','','result == Result<u32, u32>::Ok(5u32)','result == x')
# references
rs=K+"pub fn obj<'a>(k: &dyn Keep<&'a u32>, x: &'a u32) -> &'a u32 { k.keep(x) }\npub fn thr(x: &u32) -> u32 { let e = Echo; *obj(&e, x) }"
r('ref_T',rs,['thr'],"trait m::Keep<T> { fn keep(&self, x: T) -> T { ensures result == x; } }\nimpl<T> m::Keep<T> for m::Echo { fn keep(&self, x: T) -> T { ensures result == x; } }\nfn m::obj(k: &dyn m::Keep<&u32>, x: &u32) -> &u32 { ensures result == x; }\nfn m::thr(x: &u32) -> u32 { ensures result == *x; }\n",'true')
# repeated parameter
P='pub trait Pick<A, B> { fn pick(&self, a: A, b: B) -> u32; }\npub struct S;\nimpl<T: Copy> Pick<T, T> for S { fn pick(&self, a: T, b: T) -> u32 { 1 } }\npub struct O;\nimpl Pick<i32, u8> for O { fn pick(&self, a: i32, b: u8) -> u32 { 2 } }\n'
Pm=P+"pub fn f(p: &dyn Pick<i32, u8>) -> u32 { p.pick(1, 2) }\npub fn g() -> u32 { f(&O) }\npub fn f2(p: &dyn Pick<i32, i32>) -> u32 { p.pick(1, 2) }\npub fn g2() -> u32 { f2(&S) }"
Pc='trait m::Pick<A, B> { fn pick(&self, a: A, b: B) -> u32 { ensures 0 < result; } }\ntrait m::Pick<i32, u8> { fn pick(&self, a: i32, b: u8) -> u32 { ensures result == 2; } }\ntrait m::Pick<i32, i32> { fn pick(&self, a: i32, b: i32) -> u32 { ensures result == @@; } }\nimpl<T: Copy> m::Pick<T, T> for m::S { fn pick(&self, a: T, b: T) -> u32 { ensures result == 1; } }\nimpl m::Pick<i32, u8> for m::O { fn pick(&self, a: i32, b: u8) -> u32 { ensures result == 2; } }\nfn m::f(p: &dyn m::Pick<i32, u8>) -> u32 { ensures result == 2; }\nfn m::g() -> u32 { ensures result == 2; }\nfn m::f2(p: &dyn m::Pick<i32, i32>) -> u32 { ensures result == @@; }\nfn m::g2() -> u32 { ensures result == @@; }\n'
pair('rep',Pm,['g','g2'],Pc,'2','1')
# default methods
D='pub trait Keep<T> { fn keep(&self, x: T) -> T; fn two(&self, x: T) -> T { self.keep(x) } }\npub struct Echo;\nimpl<T> Keep<T> for Echo { fn keep(&self, x: T) -> T { x } }\npub fn obj(k: &dyn Keep<i32>, x: i32) -> i32 { k.two(x) }\npub fn thr(x: i32) -> i32 { let e = Echo; obj(&e, x) }'
Dc="trait m::Keep<T> { fn keep(&self, x: T) -> T { ensures result == x; } fn two(&self, x: T) -> T { ensures result == x; } }\ntrait m::Keep<i32> { fn two(&self, x: i32) -> i32 { ensures @@; } }\nimpl<T> m::Keep<T> for m::Echo { fn keep(&self, x: T) -> T { ensures result == x; } fn two(&self, x: T) -> T { ensures result == x; } }\nfn m::obj(k: &dyn m::Keep<i32>, x: i32) -> i32 { ensures @@; }\nfn m::thr(x: i32) -> i32 { ensures @@; }\n"
pair('def',D,['thr'],Dc,'result == 5','result == x')
Dc2=Dc.replace(' fn two(&self, x: T) -> T { ensures result == x; } }\nfn',' }\nfn')
pair('def2',D,['thr'],Dc2,'result == 5','result == x')
