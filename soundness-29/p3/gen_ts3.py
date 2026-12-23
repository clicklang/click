exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
O='7654p'
def t(n,params,clauses,args,pre='',k='F',ens='p[0] == 1',c='int g; void f(int *p) { *p = 2; }',sig='int32* p',ow='owns p[0..1];',by='close();',post=''):
    cfd(O,'%s_%s'%(k,n),c+'\n','import click::integer;\n'+pre+'theorem t(%s) { %s by { %s } }\nvoid f(%s) { %s requires p[0] == 1; ensures %s; } by { step_until(function.exit); have separate_ok: 1 == 1 by { close(); } apply(t(%s)); %s close(); }\n'.replace('have separate_ok: 1 == 1 by { close(); } ','')%(params,clauses,by,sig,ow,ens,args,post))
AB='a: int32*, b: int32*'
E='requires a == b; ensures '

Q='forall (r: int32*) { r == %s implies r[0] == %s }'
B='intro() { intro() { close(); } }'
n=0
for x in ('p','old(p)','a'):
  for v in ('1','old(p[0])','p[0]','old(p)[0]'):
    for how in ('have %s by { close(); }','have %s by { intro() { intro() { close(); } } }'):
      n+=1; q=Q%(x if x!='a' else 'p',v)
      t('q%d'%n,'a: int32*','requires a[0] == 1; ensures forall (r: int32*) { r == a implies r[0] == 1 }','old(p)',by=B,post=(how%q)+' instantiate(%s, p);'%q)
t('r1','a: int32*, r: int32*','requires a == r; ensures r[0] == a[0]','old(p), old(p)',post='have p[0] == old(p[0]) by { close(); }')
t('r2','a: int32*, r: int32*','ensures (a == r) implies (r[0] == a[0])','old(p), old(p)',by='intro() { close(); }',post='have (old(p) == p) implies (p[0] == old(p[0])) by { close(); }')
t('ctl','a: int32*','requires a[0] == 1; ensures forall (r: int32*) { r == a implies r[0] == 1 }','p',by=B,k='T',ens='p[0] == 2',post='') if 0 else None
