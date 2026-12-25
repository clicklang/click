import os,sys; os.environ['FORMS']='1'
import hh,random,a2; R=random; R.seed(5); C=[]
def a(P,pre='',**v): C.append((pre,P,{k:(t,a2.c(t,c)) for k,(t,c) in v.items()}))
Z='Integer'
for t in ('uint32','int64','uint64','Integer','int32'):
  s={'uint32':'u32','int64':'i64','uint64':'u64'}.get(t,'')
  for lo,hi in ((0,0),(0,1),(1,3),(3,0),(0,20),(2,2)):
    for ity,ini in ((Z,'(0 : Integer)'),('m','(0 : int32)')):
      kz='to_integer(k)' if t!=Z else 'k'
      for b in ('a + 1','a','a + '+kz,kz,f'a + to_integer(1{s} / k)' if t!=Z else 'a + truncating_quotient(1, k)',f'a + to_integer(k - 1{s})' if t!=Z else 'a - k','a + x','if k < h { a + 1 } else { a }',f'if k == 1{s} {{ a }} else {{ a + x }}','a * x','a + to_integer(1 / y)','a + (0..2).fold((0 : Integer), |c, j| { c + 1 })','a + (l..k).fold((0 : Integer), |c, j| { c + 1 })','a + (match E::B(y) { E::A => 0, E::B(w) => to_integer(w + 1) })','if a == 0 { x } else { a }'):
        if ity=='m' and ('to_integer' in b or 'x' in b or 'Integer' in b or b==kz or kz in b): continue
        F=f'(l..h).fold({ini}, |a, k| {{ {b} }})'
        for y in (0,1):
          for P in (f'{F} == x',f'{F} == 0',f'defined({F})' if ity=='m' else f'defined(to_int32({F}))',f'{F} < 2 or x == 1',f'(if {F} == x {{ y }} else {{ 1 }}) == y'):
            if '%'in P: continue
            a(P,'spec enum E { A, B(int32) }\n',l=(t,lo),h=(t,hi),x=(Z,R.choice([0,1,hi])),y=('int32',y))
    for b in (f'k < 2{s}',f'k != h',f'k - 1{s} < k',f'1{s} / k == 0{s}' if t!=Z else 'k * k == k','false','x == 1','1 / y == 1'):
      for q in('all','any'): a(f'(l..h).{q}(|k| {{ {b} }})','',l=(t,lo),h=(t,hi),x=(Z,1),y=('int32',0)); a(f'(l..h).{q}(|k| {{ {b} }}) implies l < h','',l=(t,lo),h=(t,hi),x=(Z,0),y=('int32',1))
if __name__=='__main__': print(len(C)); hh.main(C)
