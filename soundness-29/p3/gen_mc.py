exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_mb.py').read().split("W='while")[0])
O='7690d'
def z(n,loop,proof,one,oneby,t='F',res='result == 0',addens='ensures c[0] == 0; ensures count(ref(c)) == 0; ',post=''):
    cfd(O,t+'_'+n,'void one(int *c) { c[0] = c[0] + 1; }\nvoid add(int *c) { int i; i = 0; %s }\n'%loop+L,R+'void one(int32* c) { owns c[0..1]; owns authority(ref(c)); requires c[0] < 100; %s } by { step(); %s step_until(function.exit); close(); }\nvoid add(int32* c) { owns c[0..1]; owns authority(ref(c)); requires c[0] == 0; requires count(ref(c)) == 0; %s} by { step(); step(); %s %s step_until(function.exit); close(); }\n'%(one,oneby,addens,proof,post)+LK.replace('result == 0',res))
W='while (i < 3) { one(c); i = i + 1; }'
P='have c[0] == count(ref(c)); loop { decreases 3 - i; invariant 0 <= i and i <= 3; invariant c[0] <= 3; invariant c[0] == count(ref(c)); invariant defined(count(ref(c)) + 1); maintain by { step(); step(); close(); } } have c[0] == count(ref(c)); have count(ref(c)) == 0;'
E1='requires defined(count(ref(c)) + 1); ensures c[0] == old(c[0]) + 1; ensures count(ref(c)) == old(count(ref(c))) + 1;'
z('loop',W,P,E1,'create(ref(c));'); z('loopp',W,P,'produces ref(c); '+E1,'create(ref(c));')
z('loopi',W,P.replace('c[0] <= 3','c[0] <= i'),E1,'create(ref(c));'); z('loopx',W,P.replace('c[0] <= 3','0 <= c[0] and c[0] <= i'),E1,'create(ref(c));')
z('line','one(c); one(c);','step(); step(); have count(ref(c)) == 0;',E1,'create(ref(c));',addens='ensures count(ref(c)) == 0; '); z('lineT','one(c); one(c);','step(); step(); have count(ref(c)) == 2;',E1,'create(ref(c));',t='T',addens='ensures c[0] == 2; ensures count(ref(c)) == 2; ',res='result == 2')
