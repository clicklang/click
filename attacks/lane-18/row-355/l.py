import sys
exec(open('j.py').read().split("if __name__")[0])
KC='pub trait Keep<T> { fn keep(&self, x: T) -> T; }\npub struct Echo;\nimpl Keep<i32> for Echo { fn keep(&self, x: i32) -> i32 { x } }\n'
RC=KC+"pub fn t8(x: i32) -> i32 { let e = Echo; e.keep(x) }\n"+OB
IC="impl m::Keep<i32> for m::Echo { fn keep(&self, x: i32) -> i32 { ensures result == x; } }\nfn m::t8(x: i32) -> i32 { ensures result == x; }\n"
for t,v,cl in (('F','result == 5','FALSE'),('T','result == x','true')):
    blk=B.replace('@@',v); co,ct=C.replace('@@',v).split('\n')[:2]
    multi('SC_'+t,RC,{'a':(['t8'],[],IC),'n':(['obj'],[],blk+co+'\n'),'c':(['t8','obj','thr'],['a','n'],ct+'\n')},cl+' siblings, concrete')
    multi('SO_'+t,R,{'a':(['t8'],[],I+T8),'n':(['obj'],[],blk+co+'\n'),'c':(['t8','obj','thr'],['n','a'],ct+'\n')},cl+' siblings, other order')
    multi('SR_'+t,R,{'a':(['t8'],[],I+T8),'n':(['obj'],[],blk.replace('ensures','requires x <= 9; ensures')+co.replace('ensures','requires x <= 9; ensures')+'\n'),'c':(['t8','obj','thr'],['a','n'],ct.replace('ensures','requires x <= 9; ensures')+'\n')},cl+' siblings, instance requires')
sm='pub trait Keep<T> { fn keep(&self, x: T) -> T; }\npub trait Kept<T> { fn keep(&self, x: T, y: T) -> T; }\npub struct Echo;\nimpl<T> Keep<T> for Echo { fn keep(&self, x: T) -> T { x } }\nimpl<T> Kept<T> for Echo { fn keep(&self, x: T, y: T) -> T { y } }\npub fn obj(k: &dyn Kept<i32>, x: i32) -> i32 { k.keep(1, x) }\npub fn thr(x: i32) -> i32 { let e = Echo; obj(&e, x) }\npub fn ob2(k: &dyn Keep<i32>, x: i32) -> i32 { k.keep(x) }\npub fn th2(x: i32) -> i32 { let e = Echo; ob2(&e, x) }'
smc=G+I+"trait m::Kept<T> { fn keep(&self, x: T, y: T) -> T { ensures true; } }\ntrait m::Kept<i32> { fn keep(&self, x: i32, y: i32) -> i32 { ensures result == ##; } }\nimpl<T> m::Kept<T> for m::Echo { fn keep(&self, %s) -> T { ensures result == %s; } }\nfn m::obj(k: &dyn m::Kept<i32>, x: i32) -> i32 { ensures result == %s; }\nfn m::thr(x: i32) -> i32 { ensures result == %s; }\nfn m::th2(x: i32) -> i32 { ensures 0 == 0; }\nfn m::ob2(k: &dyn m::Keep<i32>, x: i32) -> i32 { ensures 0 == 0; }\n"
R0=['thr','th2']
r('sm_F',sm,R0,(smc%('x: T, y: T','y','1','1')).replace('##','x'),'FALSE'); r('sm_T',sm,R0,(smc%('x: T, y: T','y','x','x')).replace('##','y'),'true')
sw=sm.replace('fn keep(&self, x: T, y: T) -> T { y }','fn keep(&self, y: T, x: T) -> T { x }')
r('sw_F',sw,R0,(smc%('y: T, x: T','x','1','1')).replace('##','x'),'FALSE swapped names'); r('sw_T',sw,R0,(smc%('y: T, x: T','x','x','x')).replace('##','y'),'true swapped names')
cc=lambda t:t.replace('impl<T> Kept','impl<T: Copy> Kept').replace('impl<T> m::Kept','impl<T: Copy> m::Kept')
r('sn_F',cc(sm),R0,cc((smc%('x: T, y: T','y','1','1')).replace('##','x')),'FALSE'); r('sn_T',cc(sm),R0,cc((smc%('x: T, y: T','y','x','x')).replace('##','y')),'true')
r('sx_F',cc(sw),R0,cc((smc%('y: T, x: T','x','1','1')).replace('##','x')),'FALSE swapped names'); r('sx_T',cc(sw),R0,cc((smc%('y: T, x: T','x','x','x')).replace('##','y')),'true swapped names')
# fixed argument, no use of the implementation at the instance
px='pub trait Pick<A, B> { fn pick(&self, a: A, b: B) -> A; }\npub struct L;\nimpl<T> Pick<T, usize> for L { fn pick(&self, a: T, b: usize) -> T { a } }\npub fn obj(p: &dyn Pick<i32, usize>, x: i32) -> i32 { p.pick(x, 1) }\npub fn oth(p: &dyn Pick<i32, u32>, x: i32) -> i32 { p.pick(x, 1) }\npub fn thr(x: i32) -> i32 { let l = L; obj(&l, x) }'
pc="trait m::Pick<A, B> { fn pick(&self, a: A, b: B) -> A { ensures true; } }\ntrait m::Pick<i32, usize> { fn pick(&self, a: i32, b: usize) -> i32 { ensures @@; } }\ntrait m::Pick<i32, u32> { fn pick(&self, a: i32, b: u32) -> i32 { ensures result == 9; } }\nimpl<T> m::Pick<T, usize> for m::L { fn pick(&self, a: T, b: usize) -> T { ensures result == a; } }\nfn m::obj(p: &dyn m::Pick<i32, usize>, x: i32) -> i32 { ensures @X; }\nfn m::oth(p: &dyn m::Pick<i32, u32>, x: i32) -> i32 { ensures result == 9; }\nfn m::thr(x: i32) -> i32 { ensures @X; }\n"
r('px_F',px,['thr','oth'],pc.replace('@@','result == 5').replace('@X','result == 5'),'FALSE'); r('px_T',px,['thr','oth'],pc.replace('@@','result == a').replace('@X','result == x'),'true')
# supertrait, and two bounds
st=K+'pub trait Sub: Keep<i32> { fn s(&self) -> i32; }\nimpl Sub for Echo { fn s(&self) -> i32 { 1 } }\npub fn obj<Q: Sub>(k: &Q, x: i32) -> i32 { k.keep(x) }\npub fn thr(x: i32) -> i32 { let e = Echo; obj(&e, x) }'
stc=G+B+I+"trait m::Sub { fn s(&self) -> i32 { ensures result == 1; } }\nimpl m::Sub for m::Echo { fn s(&self) -> i32 { ensures result == 1; } }\n"+C.replace('m::obj(k: &dyn m::Keep<i32>','m::obj<Q: m::Sub>(k: &Q')
pair('sup',st,['thr'],stc,*FT)
tb=K+'pub fn obj<Q: Keep<i32> + Keep<u8>>(k: &Q, x: i32) -> i32 { let z: u8 = k.keep(3u8); k.keep(x) }\npub fn thr(x: i32) -> i32 { let e = Echo; obj(&e, x) }'
pair('tb',tb,['thr'],G+B+I+C.replace('m::obj(k: &dyn m::Keep<i32>','m::obj<Q: m::Keep<i32> + m::Keep<u8>>(k: &Q'),*FT)
