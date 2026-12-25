import os; os.environ['FORMS']='1'
from h import *
C=[]
def c(t,v):
    if t=='Bool': return v
    if t in('int8','uint8','int16','uint16'): return f'(({v} : int32) as {t})'
    if t=='float': return f'float32_from_bits({v})'
    if t=='double': return f'float64_from_bits({v}u64)'
    if t in IT_ or t=='Integer': return f'({v} : {t})'
    return v
IT_=['int32','uint32','int64','uint64','int128','uint128']
def a(P,pre='',**v): C.append((pre,P,{k:(t,c(t,x)) for k,(t,x) in v.items()}))
I='int32';Z='Integer'
OPT='import click::option;\n'; LST='import click::list;\n'; INT='import click::integer;\n'
O='option::Option<int32>'; N='option::Option<int32>::None'; Sm=lambda v:f'option::Option<int32>::Some({v})'
OP='import click::option;\nspec enum E { A, B(int32), C(uint32, Integer), D(Bool) }\nspec enum W { L(E), R }\n'
# matches
for s in ('E::A','E::B(0)','E::B(1)','E::B(2147483647)','E::C(1u32, 5)','E::D(true)'):
  for m in ('E::A => 0, E::B(v) => v, E::C(v, w) => 1, E::D(b) => 2','E::A => 0, E::B(v) => v + 1, E::C(v, w) => 1, E::D(b) => 2','E::A => 0, E::B(v) => 1 / v, E::C(v, w) => 1, E::D(b) => if b { 1 } else { 0 }','E::A => x, E::B(v) => if v == x { 1 } else { 0 }, E::C(v, w) => 1, E::D(b) => 2'):
    a(f'(match s {{ {m} }}) == y',OP,s=('E',s),x=(I,1),y=(I,1)); a(f'(match s {{ {m} }}) == 0',OP,s=('E',s),x=(I,0)); a(f'defined(match s {{ {m} }})',OP,s=('E',s),x=(I,0))
  a('(match s { E::A => n, E::B(v) => to_integer(v), E::C(v, w) => w, E::D(b) => 2 }) == 5',OP,s=('E',s),n=(Z,5))
  a('(match s { E::A => n, E::B(v) => to_integer(v + 1), E::C(v, w) => w, E::D(b) => 2 }) == 5',OP,s=('E',s),n=(Z,5))
  a('(match s { E::A => W::R, E::B(v) => W::L(s), E::C(v, w) => W::L(E::B(1)), E::D(b) => W::R }) == w',OP,s=('E',s),w=('W','W::R'))
  a('s == t',OP,s=('E',s),t=('E','E::B(1)')); a('W::L(s) == W::L(t)',OP,s=('E',s),t=('E','E::B(1)'))
  a('s == E::B(v)',OP,s=('E',s),v=(I,1)); a('exists (v: int32) { s == E::B(v) }',OP,s=('E',s)); a('forall (v: int32) { s != E::B(v) }',OP,s=('E',s))
  a('(if s == t { 1 } else { 0 }) == 1',OP,s=('E',s),t=('E','E::B(1)'))
  a('(if x == 0 { s } else { t }) == t',OP,s=('E',s),t=('E','E::B(1)'),x=(I,0))
  a('(match s { E::A => (0 - 1), E::B(v) => v, E::C(v, w) => x, E::D(b) => 2 }) < 0',OP,s=('E',s),x=(I,-1))
# Integer/machine conversion
for v in (0,-1,255,256,2147483647,2147483648,4294967295,4294967296,-2147483648,-2147483649,18446744073709551616):
  for t in ('int8','uint8','int16','int32','uint32','int64','uint64'):
    a(f'to_integer(to_{t}(z)) == z',z=(Z,v)); a(f'defined(to_{t}(z))',z=(Z,v)); a(f'to_{t}(z) == to_{t}(w)',z=(Z,v),w=(Z,0))
  a('to_nat(z) == to_nat(w)','import click::nat;\n',z=(Z,v),w=(Z,0)); a('to_integer(to_nat(z)) == z','import click::nat;\n',z=(Z,v))
for x,y in ((7,2),(-7,2),(7,-2),(-7,-2),(5,0),(0,0),(-1,3),(2**70,2**64),(1,1)):
  for P in ('truncating_quotient(x, y) == z','truncating_remainder(x, y) == z','x * y == z','x - y < z','truncating_quotient(x, y) * y + truncating_remainder(x, y) == x','0 <= truncating_remainder(x, y)','defined(to_int32(truncating_quotient(x, y)))','-x == z','x * x >= 0'):
    q=0 if y==0 else (abs(x)//abs(y))*(1 if x*y>=0 else -1)
    for z in (q,x-q*y,0): a(P,x=(Z,x),y=(Z,y),z=(Z,z))
# floats
F32=['0','0x80000000','0x3f800000','0xbf800000','0x7f800000','0xff800000','0x7fc00000','0x7f800001','1','0x7f7fffff','0x4f000000','0xcf000000']
for i,x in enumerate(F32):
  for y in F32:
    for P in ('x == y','ieee_eq(x, y)','x < y','x <= y','x + y == x','x * y == y','x / y == x'):
      a(P,x=('float',x),y=('float',y))
  for P in ('isnan(x)','isfinite(x)','isinf(x)','iszero(x)','signbit(x)','-x == x','x - x == float32_from_bits(0)','defined(x as int32)','(x as int32) == 0','(x as double) == (x as double)','defined(x as uint8)','(x as uint32) == 1u32','isnan(x as double)','ieee_eq((x as double) as float, x)'): a(P,x=('float',x))
for v in (0,1,-1,16777217,2147483647):
  a('((x as float) as int32) == x',x=(I,v)); a('(x as float) == float32_from_bits(0)',x=(I,v)); a('defined((x as float) as int32)',x=(I,v)); a('((x as double) as int32) == x',x=(I,v)); a('(x as float) < (y as float)',x=(I,v),y=(I,2147483647))
# sequences
for x,y in ((1,1),(1,2),(0,0)):
  for P in ('[x] ++ [y] == [y, x]','x in [y]','x in []','[x, y] == [x]','[x] ++ [] == [y]','not (x in [y, 1])','x in [1] ++ [y]','[x] == [] ++ [y]','[x + 1] == [y + 1]','[1 / x] == [1 / y]','(1 / x) in [y]','x in [y, 1 / y]'): a(P,x=(I,x),y=(I,y))
  for P in ('x == y','(x == y) == true','to_integer(x) == to_integer(y)','(x as uint8) == (y as uint8)'): a(P,x=(I,x),y=(I,y))
# bools
for p in ('true','false'):
  for q in ('true','false'):
    for P in ('p == q','p and q','p or not q','(p and q) == p','(p or q) == q','not p','(if p { q } else { p }) == p','p implies q','(p implies q) == true','(p == q) == q','(p as int32) == 1','(p as int32) + (q as int32) == 1'): a(P,p=('Bool',p),q=('Bool',q))
