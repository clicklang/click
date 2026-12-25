import os,sys; os.environ['FORMS']='1'
import hh,random; R=random
I='int32'; C=[]
def a(P,pre='',**v): C.append((pre,P,{k:(I,f'({c} : int32)') for k,c in v.items()}))
M=2147483647
EN='spec enum E { A, B(int32), D(int32, int32) }\nspec enum L { N, C(int32, L) }\n'
FN=EN+'function dbl(q: int32) -> int32 { q + q }\nfunction inv(q: int32) -> int32 { 1 / q }\nfunction cap(q: int32, r: int32) -> int32 { if q < r { q + 1 } else { q } }\npredicate small(q: int32) { q + 1 < 5 }\n'
B=['a + k','a + 1','a + k * x','a + 1 / k','a + 1 / x','a + k / k','if k < x { a } else { a + 1 }','if a == 0 { 1 } else { 1 / a }','1 / a','a - 1','a * a','a << k','(let s = a + k; s)','a + (if k == x { 1 / (k - x) } else { 0 })','inv(k)','dbl(a)','cap(a, k)','a + (match E::B(k) { E::A => 0, E::B(w) => w, E::D(p, q) => p })','(match E::B(a) { E::A => 0, E::B(w) => w + 1, E::D(p, q) => p })','(0..k).fold(a, |c, j| { c + j })','(0..k).fold(a, |c, j| { c + 1 / j })','(0..2).fold(a, |c, j| { c + k })','(0..x).fold(k, |c, j| { a })','(k..x).fold(a, |c, j| { c + 1 })','(0..x).fold(a, |a, k| { a + k })','x']
def st(b): return b
for lo,hi in ((0,0),(0,1),(1,3),(0,3),(3,0),(-1,1),(0,20)):
  for x in (0,1,2):
    for i,b in enumerate(B):
      for ini in ((0,) if i>3 else (0,M)):
        F=f'(l..h).fold(({ini} : int32), |a, k| {{ {b} }})'
        a(f'defined({F})',FN,l=lo,h=hi,x=x); a(f'{F} == {("(%d : int32)"%R.choice([0,1,x,hi,ini]))}',FN,l=lo,h=hi,x=x)
        if i%2: a(f'forall (u: int32) {{ u == x implies defined({F.replace("x","u").replace("ma u","max")}) }}',FN,l=lo,h=hi,x=x); a(f'exists (u: int32) {{ u == x and {F.replace("x","u")} == 0 }}',FN,l=lo,h=hi,x=x)
        else: a(f'(let w = {F}; defined(w + x))',FN,l=lo,h=hi,x=x); a(f'{F} == 0 or defined(1 / {F})',FN,l=lo,h=hi,x=x)
    for b in ('1 / k == x','defined(1 / k)','small(k)','k + x > 0','exists (w: int32) { w == k + x }','forall (w: int32) { w == k implies w + 1 > x }','(l..k).all(|j| { j != x })','(0..k).fold(0, |c, j| { c + 1 }) == k','(match E::B(k) { E::A => 0, E::B(w) => w, E::D(p, q) => p }) != x','defined(k / x)','k != x implies 1 / (k - x) < 5','dbl(k) == k + k','k << 31 == x'):
      a(f'(l..h).all(|k| {{ {b} }})',FN,l=lo,h=hi,x=x); a(f'(l..h).any(|k| {{ {b} }})',FN,l=lo,h=hi,x=x)
      a(f'forall (k: int32) {{ l <= k and k < h implies {b if "implies" not in b else "("+b+")"} }}',FN,l=lo,h=hi,x=x)
      a(f'(l..h).all(|k| {{ {b} }}) == true' if 0 else f'not (l..h).all(|k| {{ {b} }})',FN,l=lo,h=hi,x=x)
if __name__=='__main__': print(len(C)); hh.main(C)
