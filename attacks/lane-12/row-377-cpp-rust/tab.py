import collections,sys
T=[l.split() for l in open('truth')]
for b in sys.argv[1:]:
    r=dict(l.split() for l in open('res.'+b)); c=collections.Counter((x[2],x[1],r[x[0]]) for x in T if x[0] in r)
    print(b); 
    for lp in dict.fromkeys(x[2] for x in T): print('  ',lp,{('true' if t=='1' else 'false')+(' verify' if q=='0' else ' refused' if q=='1' else ' exit'+q):v for (l,t,q),v in sorted(c.items()) if l==lp})
    ok={(x[2],x[3],x[4]) for x in T if x[1]=='1' and r.get(x[0])=='0'}; f=[x for x in T if x[1]=='0' and x[0] in r]
    print('   false',len(f),'with twin',sum((x[2],x[3],x[4]) in ok for x in f),'accepted',sum(r[x[0]]=='0' for x in f))
