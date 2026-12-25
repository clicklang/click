import os; os.environ['FORMS']='1'
import hh,a2; C=[]
def a(P,**v): C.append(('',P,{k:(t,a2.c(t,c)) for k,(t,c) in v.items()}))
for t,lo in (('int64',3000000000),('int64',2147483646),('int64',-3000000000),('int64',0),('int64',2147483648),('uint32',3000000000),('uint32',2147483647),('uint32',0),('uint64',3000000000),('uint8',100),('int8',-128),('uint16',40000),('int32',-3)):
  s={'uint32':'u32','int64':'i64','uint64':'u64'}.get(t,'')
  for d in (0,1,2,3):
    for q in ('any','all'):
      for b in ('k == m','k != m','false','true','to_integer(k) < 0','0 <= to_integer(k)','to_integer(k) == to_integer(m)','k < m','k <= m','(k as int64) == (m as int64)','k / 2 == m / 2','(k as uint64) == (m as uint64)','k >> 1 == m >> 1','l <= k'):
        for m in (lo,lo+1): a(f'(l..h).{q}(|k| {{ {b} }})',l=(t,lo),h=(t,lo+d),m=(t,m))
if __name__=='__main__': print(len(C)); hh.main(C)
