import sys,collections
r={l.split('\t')[0]:l.rstrip('\n').split('\t') for l in open(sys.argv[1])}
T={l.split()[0]:tuple(map(int,l.split()[1:])) for l in open(sys.argv[2])}
c=collections.Counter(); bad=[];miss=[]
for k,(lo,hi) in T.items():
    t=lo>=0 and hi<=24; v=r[k][1]; c[t,v]+=1
    if not t and v=='pass': bad.append((k,lo,hi))
    if t and v!='pass': miss.append(k)
print(dict(c)); print('ACCEPTED FALSE',len(bad),bad[:20]); print('refused true',len(miss),miss[:60])
