from h import *
from a5 import c,IT_
import a5
os.environ.pop('FORMS',None)
C=[]
def a(P,pre='',**v): C.append((pre,P,{k:(t,c(t,x)) for k,(t,x) in v.items()}))
I='int32'
# pointers, x is null or symbolic: keep p as a real parameter by using null
for t,vals in (('int32',(0,1,-1,2147483647,-2147483648,536870912,1073741824)),('uint64',(0,1,2**61,2**62,2**63,2**64-1)),('int64',(0,1,-1,2**61,2**62,-2**62,-2**63)),('uint32',(0,1,2**30,2**31,2**32-1))):
  for x in vals:
    for y in (0,1,x):
      for P in ('p + x == p + y','p + x == p','address(p + x) == address(p + y)','address(p + x) == address(p)','(p + x) + y == p','contains(memory(p[0..x]), memory(p[y..x]))','separate(memory(p[0..x]), memory(p[x..y]))','memory(p[x..y]) == memory(p[y..x])','contains(memory(p[x..y]), memory(p[0..1]))','separate(memory(p[x]), memory(p[y]))','separate(memory(p[x..x]), memory(p[0..1]))','viewable(memory(p[x..y]))','aligned(p + x, 4)','p + x == q','defined(p + x)','defined((p + x) - p)'):
        if y==x and P in('p + x == p',): continue
        C.append(('',P,{'x':(t,c(t,x)),'y':(t,c(t,y))}))
