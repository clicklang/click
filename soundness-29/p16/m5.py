import g,itertools
from concurrent.futures import ThreadPoolExecutor
fa=['requires a == 3107472670;','requires b == 2;','requires c == 0;']; J=[]
for X in ['(a || (-1))','(a || 1)','(a || b)','(a ? 1 : 2)','(b || a)']:
  for A in [('unsigned a','uint32 a',fa),('unsigned a','uint32 a',['requires a == 40;']+fa[1:]),('int a','int32 a',['requires a == 40;']+fa[1:])]:
    for sub in [(0,1,2),(0,1),(0,2)]:
      J.append((X,A[0],' '.join(A[2][i] for i in sub),A[1],'>>'))
for a,k,f in (('long a','int64 a','requires a == 4611686018427387904;'),('long a','int64 a',''),('int a','int32 a','requires a == 1;')):
  for c,q in (('c ? 0 : b','requires b == 2147483648; requires c == 0 - 32768;'),('c ? 0 : b','requires c == 0 - 1;'),('c ? 0 : b','requires c == 0 - 32768;'),('c ? 0 : b','requires b == 0;'),('b ? c : b','requires b == 2147483648; requires c == 0 - 32768;'),('0 ? 0 : b','requires b == 2147483648; requires c == 0 - 32768;')):
    J.append((c,a,f+q,k,'j'))
def go(x):
    X,a,q,k,m=x
    if m=='j': s,p,R=f'long f({a}, unsigned int b, short c) {{ c = (c >= b) ? (a << c) : ({X}); return 0; }}',f'{k}, uint32 b, int16 c','int64'
    else: s,p,R=f'int f({a}, long b, unsigned short c) {{ return {X} >> (b ? a : c); }}',f'{k}, int64 b, uint16 c','int32'
    r=g.click('q'+str(abs(hash(x))),s+'\n',f'{R} f({p}) {{ {q} ensures 0 == 0; }}\n'); return r[0],s,q
with ThreadPoolExecutor(3) as ex:
    for r in ex.map(go,J):
        if r[0]=='INT': print(*r)
