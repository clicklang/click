exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_sh.py').read().split("# theorem over")[0].replace("O='7654'","O='7654b'"))
def two(nm,body,extra='',kind='predicate',ret=''):
  for l,v in (('F',1),('T',2)):
    B=body%v
    P='%s q(a: int32*, b: int32*)%s { %s }\n'%(kind,ret,B)
    raw('%s_%s_self'%(l,nm),P,'have q(old(p), p) by { reveal(q(old(p), p)); close(); }',ens='ensures q(old(p), p);')
    # the same body as a plain theorem conclusion: from q(a,b) conclude b[0]==v, checked in one state
    P2=P+'theorem u(a: int32*, b: int32*) { requires q(a, b); ensures b[0] == %d by { reveal(q(a, b)); close(); } }\n'%v
    raw('%s_%s_use'%(l,nm),P2,'have q(old(p), p) by { reveal(q(old(p), p)); close(); } apply(u(old(p), p)); have p[0] == %d by { close(); }'%v,ens='ensures 0 == 1;' if l=='F' else 'ensures p[0] == 2;')
    raw('%s_%s_use2'%(l,nm),P2,'have q(old(p), p) by { reveal(q(old(p), p)); close(); } have q(p, p) by { reveal(q(p, p)); close(); }',ens='ensures q(p, p);')
two('c','let c = b; c[0] == %d'); two('nested','let a = b; let b = a; b[0] == %d'); two('a','let a = b; a[0] == %d'); two('cab','let c = b; c[0] == %d and a == b'); two('m','(match Box::Full(b) { Box::Empty => 0, Box::Full(c) => c[0] }) == %d'); two('fn','let c = b; c[0] == %d',kind='function',ret=' -> Bool')
two('plainb','b[0] == %d')
# theorem conclusion through an alias
for k,b,pf in (('let','let c = a; c[0] == 1',''),('m','(match Box::Full(a) { Box::Empty => 1, Box::Full(c) => c[0] }) == 1',''),('ex','exists(c: int32*) { c == a and c[0] == 1 }','witness(a); ')):
    raw('F_th_'+k,'theorem t(a: int32*) { requires a[0] == 1; ensures %s by { %sclose(); } }'%(b,pf),'apply(t(old(p))); have p[0] == 1 by { %sclose(); }'%('let w = obtain(exists(c: int32*) { c == old(p) and c[0] == 1 }); ' if k=='ex' else ''))
