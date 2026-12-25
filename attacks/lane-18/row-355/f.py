import sys
exec(open('c.py').read().split('for i,q in')[0])
r('and2_T',K+OB,['thr'],G+"trait m::Keep<i32> { fn keep(&self, x: i32) -> i32 { ensures result == x; ensures x == result; ensures result <= x; } }\n"+I+C.replace('@@','result == x'),'true split')
# promise needing requires for its proof
def B2(rq,en): return "trait m::Keep<i32> { fn keep(&self, x: i32) -> i32 { requires %s; ensures %s; } }\n"%(rq,en)
for n,rq,en,cl in (('rA_T','x <= 9','result <= 9','true'),('rB_F','x <= 9','result <= 8','FALSE'),('rC_T','0 <= x; requires x <= 9','result <= 10','true'),('rD_T','x == 3','result == 3','true'),('rE_T','x < 9','result != 9','true'),('rF_F','x < 9','result != 8','FALSE'),('rG_T','x % 2 == 0','result % 2 == 0','true'),('rH_T','x <= 9','result as i64 <= 9','true'),('rI_F','x <= 9','result as u32 <= 9u32','FALSE (negative)'),('rJ_F','x != 0','result > 0','FALSE')):
    r(n,K+OB,['thr'],G+B2(rq,en)+I+C.replace('@@','0 == 0').replace('fn m::obj(k: &dyn m::Keep<i32>, x: i32) -> i32 {','fn m::obj(k: &dyn m::Keep<i32>, x: i32) -> i32 { requires %s;'%rq).replace('fn m::thr(x: i32) -> i32 {','fn m::thr(x: i32) -> i32 { requires %s;'%rq),cl)
# unused instance: block present, no such use named in crate
r('unus_F',K+"pub fn thr(x: u8) -> u8 { let e = Echo; e.keep(x) }",['thr'],G+B.replace('@@','result == 5')+I+"fn m::thr(x: u8) -> u8 { ensures result == x; }\n",'FALSE promise, no use')
# instance wider: impl silent
for n,imp in (('sil','ensures true;'),('sil2','')):
    for s,g in (('F','ensures true;'),):
        r(n+'_'+s,K+OB,['thr'],G.replace('ensures result == x;',g)+B.replace('@@','result == 5')+I.replace('ensures result == x;',imp)+C.replace('@@','result == 5'),'FALSE')
# two instances, promise on the other
two=K+"pub fn obj(k: &dyn Keep<i32>, x: i32) -> i32 { k.keep(x) }\npub fn ob8(k: &dyn Keep<u8>, x: u8) -> u8 { k.keep(x) }\npub fn thr(x: i32) -> i32 { let e = Echo; ob8(&e, 4); obj(&e, x) }"
r('two_F',two,['thr'],G+B.replace('@@','result == x')+"trait m::Keep<u8> { fn keep(&self, x: u8) -> u8 { ensures result == 5u8; } }\n"+I+C.replace('@@','result == x')+"fn m::ob8(k: &dyn m::Keep<u8>, x: u8) -> u8 { ensures result == 5u8; }\n",'FALSE')
r('two_T',two,['thr'],G+B.replace('@@','result == x')+"trait m::Keep<u8> { fn keep(&self, x: u8) -> u8 { ensures result <= x; } }\n"+I+C.replace('@@','result == x')+"fn m::ob8(k: &dyn m::Keep<u8>, x: u8) -> u8 { ensures result <= x; }\n",'true')
# same method name as other trait's
sm='pub trait Keep<T> { fn keep(&self, x: T) -> T; }\npub trait Kept<T> { fn keep(&self, x: T, y: T) -> T; }\npub struct Echo;\nimpl<T> Keep<T> for Echo { fn keep(&self, x: T) -> T { x } }\nimpl<T> Kept<T> for Echo { fn keep(&self, x: T, y: T) -> T { y } }\npub fn obj(k: &dyn Kept<i32>, x: i32) -> i32 { k.keep(1, x) }\npub fn thr(x: i32) -> i32 { let e = Echo; obj(&e, x) }'
smc=G+I+"trait m::Kept<T> { fn keep(&self, x: T, y: T) -> T { ensures true; } }\ntrait m::Kept<i32> { fn keep(&self, x: i32, y: i32) -> i32 { ensures result == ##; } }\nimpl<T> m::Kept<T> for m::Echo { fn keep(&self, %s) -> T { ensures result == %s; } }\nfn m::obj(k: &dyn m::Kept<i32>, x: i32) -> i32 { ensures result == %s; }\nfn m::thr(x: i32) -> i32 { ensures result == %s; }\n"
r('sm_F',sm,['thr'],(smc%('x: T, y: T','y','1','1')).replace('##','x'),'FALSE')
r('sm_T',sm,['thr'],(smc%('x: T, y: T','y','x','x')).replace('##','y'),'true')
# renamed parameters in the impl: swapped names
sw=sm.replace('fn keep(&self, x: T, y: T) -> T { y }','fn keep(&self, y: T, x: T) -> T { x }')
r('sw_F',sw,['thr'],(smc%('y: T, x: T','x','1','1')).replace('##','x'),'FALSE swapped names')
r('sw_T',sw,['thr'],(smc%('y: T, x: T','x','x','x')).replace('##','y'),'true swapped names')
