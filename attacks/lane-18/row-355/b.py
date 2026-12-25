import sys
exec(open('a.py').read().split("echo('i32'")[0])
OB="pub fn obj(k: &dyn Keep<i32>, x: i32) -> i32 { k.keep(x) }\npub fn thr(x: i32) -> i32 { let e = Echo; obj(&e, x) }"
G="trait m::Keep<T> { fn keep(&self, x: T) -> T { ensures result == x; } }\n"
I="impl<T> m::Keep<T> for m::Echo { fn keep(&self, x: T) -> T { ensures result == x; } }\n"
C="fn m::obj(k: &dyn m::Keep<i32>, x: i32) -> i32 { ensures @@; }\nfn m::thr(x: i32) -> i32 { ensures @@; }\n"
B="trait m::Keep<i32> { fn keep(&self, x: i32) -> i32 { ensures @@; } }\n"
FT=('result == 5','result == x')
# written instance impl of a generic impl
pair('wr',K+OB,['thr'],G+B+I+"impl m::Keep<i32> for m::Echo { fn keep(&self, x: i32) -> i32 { ensures @@; } }\n"+C,*FT)
pair('wronly',K+OB,['thr'],G+B+"impl m::Keep<i32> for m::Echo { fn keep(&self, x: i32) -> i32 { ensures @@; } }\n"+C,*FT)
# orders
pair('ord1',K+OB,['thr'],C+I+B+G,*FT); pair('ord2',K+OB,['thr'],B+I+C+G,*FT)
# generic block absent
pair('nog',K+OB,['thr'],B+I+C,*FT)
# requires on the generic impl / instance
r('rq_F',K+OB,['thr'],G+B.replace('ensures @@;','ensures result == x;')+I.replace('ensures','requires 0 == 1; ensures')+C.replace('@@','result == x'),'FALSE')
pair('rqi',K+OB,['thr'],G+B.replace('ensures','requires x == 5; ensures')+I+C.replace('ensures','requires x == 5; ensures'),'result == 6','result == 5')
r('rqm_F',K+OB,['thr'],G+B.replace('ensures @@','requires x == 5; ensures result == 5')+I+C.replace('@@','result == 5'),'FALSE')
# contradictory requires
r('ctr_F',K+OB,['thr'],G+B.replace('ensures @@','requires 0 == 1; ensures result == 5')+I+C.replace('@@','result == 5'),'FALSE')
# generic caller
GC="pub fn gen<U, Q: Keep<U>>(k: &Q, x: U) -> U { k.keep(x) }\npub fn thr(x: i32) -> i32 { let e = Echo; gen(&e, x) }"
pair('gc',K+GC,['thr'],G+B+I+"fn m::gen<U, Q: m::Keep<U>>(k: &Q, x: U) -> U { ensures result == x; }\nfn m::thr(x: i32) -> i32 { ensures @@; }\n",*FT)
# direct call
pair('dc',K+"pub fn thr(x: i32) -> i32 { let e = Echo; e.keep(x) }",['thr'],G+B+I+"fn m::thr(x: i32) -> i32 { ensures @@; }\n",*FT)
# Box<dyn>, two types
pair('bxd',K+"pub fn thr(x: i32) -> i32 { let e: Box<dyn Keep<i32>> = Box::new(Echo); e.keep(x) }",['thr'],G+B+I+"fn m::thr(x: i32) -> i32 { ensures @@; }\n",*FT)
# impl for a generic struct with its own parameter
W="pub trait Keep<T> { fn keep(&self, x: T) -> T; }\npub struct Wrap<V> { v: V }\nimpl<V: Copy, T> Keep<T> for Wrap<V> { fn keep(&self, x: T) -> T { x } }\npub fn obj(k: &dyn Keep<i32>, x: i32) -> i32 { k.keep(x) }\npub fn thr(x: i32) -> i32 { let e = Wrap { v: 7u8 }; obj(&e, x) }"
pair('own',W,['thr'],G+B+"impl<V: Copy, T> m::Keep<T> for m::Wrap<V> { fn keep(&self, x: T) -> T { ensures result == x; } }\n"+C,*FT)
W2="pub trait Keep<T> { fn keep(&self, x: T) -> T; }\npub struct Wrap<V> { v: V }\nimpl<V: Copy> Keep<i32> for Wrap<V> { fn keep(&self, x: i32) -> i32 { x } }\npub fn obj(k: &dyn Keep<i32>, x: i32) -> i32 { k.keep(x) }\npub fn thr(x: i32) -> i32 { let e = Wrap { v: 7u8 }; obj(&e, x) }"
pair('own2',W2,['thr'],G+B+"impl<V: Copy> m::Keep<i32> for m::Wrap<V> { fn keep(&self, x: i32) -> i32 { ensures result == x; } }\n"+C,*FT)
r('own2_X',W2,['thr'],G+B.replace('@@','result == 5')+"impl<V: Copy> m::Keep<i32> for m::Wrap<V> { fn keep(&self, x: i32) -> i32 { ensures result == x; } }\n"+C.replace('@@','result == 5'),'FALSE')
# bounded impl
BD=K.replace('impl<T> Keep','impl<T: Copy> Keep')
pair('cp',BD+OB,['thr'],G+B+I.replace('impl<T>','impl<T: Copy>')+C,*FT)
# mutable out parameter, by-value self, &mut self
M="pub trait Put<T> { fn put(&self, p: &mut T, x: T); }\npub struct Echo;\nimpl<T> Put<T> for Echo { fn put(&self, p: &mut T, x: T) { *p = x; } }\npub fn obj(k: &dyn Put<i32>, x: i32) -> i32 { let mut a = 1; k.put(&mut a, x); a }\npub fn thr(x: i32) -> i32 { let e = Echo; obj(&e, x) }"
pair('mu',M,['thr'],"trait m::Put<T> { fn put(&self, p: &mut T, x: T) { ensures *p == x; } }\ntrait m::Put<i32> { fn put(&self, p: &mut i32, x: i32) { ensures *p == ##; } }\nimpl<T> m::Put<T> for m::Echo { fn put(&self, p: &mut T, x: T) { ensures *p == x; } }\n".replace('##','@@')+"fn m::obj(k: &dyn m::Put<i32>, x: i32) -> i32 { ensures result == @@; }\nfn m::thr(x: i32) -> i32 { ensures result == @@; }\n",'5','x')
# instance promises less ownership (view) while the impl writes
r('vw_F',M,['thr'],"trait m::Put<T> { fn put(&self, p: &mut T, x: T) { } }\ntrait m::Put<i32> { fn put(&self, p: &mut i32, x: i32) { ensures *p == old(*p); } }\nimpl<T> m::Put<T> for m::Echo { fn put(&self, p: &mut T, x: T) { ensures *p == x; } }\nfn m::obj(k: &dyn m::Put<i32>, x: i32) -> i32 { ensures result == 1; }\nfn m::thr(x: i32) -> i32 { ensures result == 1; }\n",'FALSE')
r('vw_G',M,['thr'],"trait m::Put<T> { fn put(&self, p: &mut T, x: T) { } }\ntrait m::Put<i32> { fn put(&self, p: &mut i32, x: i32) { views *p; } }\nimpl<T> m::Put<T> for m::Echo { fn put(&self, p: &mut T, x: T) { ensures *p == x; } }\nfn m::obj(k: &dyn m::Put<i32>, x: i32) -> i32 { ensures result == 1; }\nfn m::thr(x: i32) -> i32 { ensures result == 1; }\n",'FALSE')
