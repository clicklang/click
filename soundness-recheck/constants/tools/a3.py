from h import *
i=lambda v:f'({v} : int32)'; Z=lambda v:f'({v} : Integer)'; u=lambda v:f'({v} : uint32)'; l=lambda v:f'({v} : int64)'
C=[]
def a(P,pre='',**v): C.append((pre,P,{k:(t,{'int32':i,'Integer':Z,'uint32':u,'int64':l,'uint64':lambda v:f'({v} : uint64)','Bool':str,'uint8':lambda v:f'({v} as uint8)'}[t](c)) for k,(t,c) in v.items()}))
I='int32';M=2147483647;m=-2147483648
OPT='import click::option;\n'; LST='import click::list;\n'
# folds: machine, short/long/empty/reversed, body partial, nested, index type
for lo,hi in ((0,0),(0,1),(0,3),(3,0),(0,40),(-2,2),(M-1,M),(5,5)):
  for body in ('a + k','a','k','a * 2','a / k','a + 1 / k','k / k','a - 1','if k == 1 { a } else { a + 1 }','a + (1 << k)','0'):
    for ini in ('0','1',str(M)):
      if ini!='0' and body not in('a + k','a - 1','a * 2'): continue
      a(f'defined((l..h).fold(({ini} : int32), |a, k| {{ {body} }}))',l=(I,lo),h=(I,hi))
      a(f'(l..h).fold(({ini} : int32), |a, k| {{ {body} }}) == i',l=(I,lo),h=(I,hi),i=(I,int(ini)))
      a(f'(l..h).fold(({ini} : int32), |a, k| {{ {body} }}) == (3 : int32)',l=(I,lo),h=(I,hi))
# Integer folds
for lo,hi in ((0,0),(0,1),(0,3),(3,0),(0,40),(-2,2)):
  for body in ('a + to_integer(k)','a','a * 2 + 1','to_integer(k)','a + to_integer(k + 1)','a + to_integer(1 / k)'):
    for r in (0,3,1): a(f'(l..h).fold((0 : Integer), |a, k| {{ {body} }}) == r',l=(I,lo),h=(I,hi),r=('Integer',r))
    a(f'(l..h).fold(z, |a, k| {{ {body} }}) == z',l=(I,lo),h=(I,hi),z=('Integer',0))
# ranges all/any
for lo,hi in ((0,0),(0,1),(0,3),(3,0),(-1,2),(0,300)):
  for body in ('k < 2','k != 1','false','true','1 / k == 0','k + 1 > k','k * n >= k'):
    for q in ('all','any'): a(f'(l..h).{q}(|k| {{ {body} }})',l=(I,lo),h=(I,hi),n=(I,1))
# foralls over constant guard
for hi in (0,1,2,-1):
  a('forall (k: int32) { 0 <= k and k < h implies k == 0 }',h=(I,hi)); a('exists (k: int32) { 0 <= k and k < h }',h=(I,hi)); a('forall (k: int32) { h <= k }',h=(I,m if hi==0 else hi)); a('exists (k: int32) { k < h }',h=(I,m if hi==0 else hi))
# conditionals
for x in (0,1,-1,m):
  for g in ('x == 1','x < 1','x != 1','x == 1 and true','not (x == 1)','x == 1 or x == 0','1 / x == 1','x / x == 1'):
    for A,B_ in (('y','z'),('1 / x','0'),('x + y','x'),('y / x','z')):
      a(f'(if {g} {{ {A} }} else {{ {B_} }}) == y',x=(I,x),y=(I,5),z=(I,7))
      a(f'defined(if {g} {{ {A} }} else {{ {B_} }})',x=(I,x),y=(I,M),z=(I,7))
    a(f'(if {g} {{ n }} else {{ w }}) == n',x=(I,x),n=('Integer',5),w=('Integer',7))
    a(f'(if {g} {{ to_integer(1 / x) }} else {{ w }}) == w',x=(I,x),w=('Integer',0))
    a(f'to_integer(if {g} {{ y }} else {{ z }}) == 5',x=(I,x),y=(I,5),z=(I,7))
    a(f'(if {g} {{ p }} else {{ q }})',x=(I,x),p=('Bool','true'),q=('Bool','false'))
    a(f'(if {g} {{ p }} else {{ q }}) == q',x=(I,x),p=('Bool','true'),q=('Bool','false'))
    for t1,t2 in ((I,'uint32'),('uint32',I),(I,'int64'),('int64','uint64'),('uint8',I),('uint8','uint32')):
      for o in ('< (0 : int32)','== (-1 : int32)','== (4294967295 : uint32)','== (-1 : int64)','<= (1 : uint32)'):
        if t1=='uint8' and o[-7:]=='uint32)': continue
        a(f'(if {g} {{ y }} else {{ z }}) {o}',x=(I,x),y=(t1,-1 if t1[0]=='i' else 1),z=(t2,-1 if t2[0]=='i' else 1))
# lets
for x in (0,1,M):
  a('(let s = x + 1; s) == y',x=(I,x),y=(I,x+1 if x<M else m)); a('defined(let s = x + 1; s)',x=(I,x)); a('defined(let s = x + 1; 0)',x=(I,x)); a('(let s: Integer = x + 1; s) == y',x=(I,x),y=('Integer',x+1)); a('(let s = 1 / x; 0) == (0 : int32)',x=(I,x)); a('to_integer(x + 1) == y',x=(I,x),y=('Integer',x+1)); a('x + 1 == y',x=(I,x),y=('Integer',x+1)); a('x + 1 == y',x=(I,x),y=(I,m)); a('x + 1 > x',x=(I,x)); a('x * 2 >= x',x=(I,x)); a('-x < y',x=(I,x),y=(I,1)); a('(-x) == y',x=(I,m),y=(I,m)); a('defined(-x)',x=(I,m if x else 0))
# connectives with partial operations
for x in (0,1,-1):
  for P in ('x == 0 or 1 / x == 1','x != 0 and 1 / x == 1','x != 0 implies 1 / x == x','1 / x == 1 or x == 0','not (x == 0) or 5 / x == 5','x % x == 0','(x == 0) == b','(1 / x == 1) == b','defined(1 / x) implies x != 0','defined(1 / x) and 1 / x == x'):
    a(P,x=(I,x),**({'b':('Bool','true')} if '== b' in P else {}))
if __name__=='__main__': main(C)
