import sys
exec(open('b.py').read().split("# written instance impl")[0])
Q=["result == x","x == result","result <= x","x <= result","result - x == 0","result == x + 0","result < x + 1","result * 1 == x","result == x and x == result","result >= x or result == 5","x == 3 implies result == 3","result + x == 2 * x","result as i64 == x as i64","not (result != x)","result != x + 1","to_integer(result) == to_integer(x)","result == old(x)","exists (k: i32) { k == result }","forall (k: i32) { k == x implies k == result }","x > 0 implies result > 0","0 == 0"]
for i,q in enumerate(Q):
    r('q%02d_T'%i,K+OB,['thr'],G+B.replace('@@',q)+I+C.replace('@@','0 == 0'),'true  '+q)
Z=["result == x + 1","result < x","result as u8 as i32 == x","result == 5 or result == 6","x == 3 implies result == 4","forall (k: i32) { k == result }","exists (k: i32) { k != k }","result - x == 1","result < x + 0","result >= 0","x + 1 > x","result / 2 * 2 == x","result & 1 == 0","1 == 0","result == x and result == 5","result != 5","to_integer(result) == to_integer(x) + 1","result == old(x) + 1"]
for i,q in enumerate(Z):
    r('z%02d_F'%i,K+OB,['thr'],G+B.replace('@@',q)+I+C.replace('@@','0 == 0'),'FALSE '+q)
# the generic impl's extern
r('ex',K+OB,['thr'],G+B.replace('@@','result == 5')+"impl<T> m::Keep<T> for m::Echo { extern fn keep(&self, x: T) -> T { ensures result == x; } }\n"+C.replace('@@','result == 5'),'FALSE extern')
# inconsistent requires on instance vs generic impl with requires
r('rqb_F',K+OB,['thr'],"trait m::Keep<T> { fn keep(&self, x: T) -> T { requires x != x; ensures result != x; } }\n"+B.replace('@@','result == 5')+I.replace('ensures','requires x != x; ensures')+C.replace('@@','result == 5'),'FALSE')
