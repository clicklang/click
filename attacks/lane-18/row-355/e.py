import sys
exec(open('c.py').read().split('for i,q in')[0])
# same promises with a concrete implementation
KC=K.replace('impl<T> Keep<T> for Echo { fn keep(&self, x: T) -> T','impl Keep<i32> for Echo { fn keep(&self, x: i32) -> i32')
IC="impl m::Keep<i32> for m::Echo { fn keep(&self, x: i32) -> i32 { ensures result == x; } }\n"
for i,q in enumerate(Q): r('c%02d'%i,KC+OB,['thr'],G+B.replace('@@',q)+IC+C.replace('@@','0 == 0'),'true, concrete  '+q)
