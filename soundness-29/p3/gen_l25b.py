src=open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_l25.py').read().split("E2='step")[0].replace("'l25'","'l25b'")
exec(src)
E2='step_until(function.exit); close();'
V='resource vw(p: int32*) { views *p; }\n'; V2=V+'resource vv(p: int32*) { owns vw(p); }\n'
st='int32 st(int32* p, int32* q) { %s requires viewable(p[0..1]); requires *p == 0; ensures result == 0; } by { %s step(); have *p == 0 by close(); step_until(function.exit); close(); }\n'
SC='int st(int *p, int *q) { *q = 1; return *p; }\n'
for t,rq,own in (('F','requires p == q; ','consumes *p; '),('T','requires separate(memory(p[0..1]), memory(q[0..1])); ','consumes *p; consumes *q; ')):
  def k(n,body,con,proof,pre='',cpre=''):
    cfd('l25b',t+'_'+n,'struct s { int a; int b; };\n'+cpre+'int f(int *p, int *q) { %s }\n'%body,pre+'int32 f(int32* p, int32* q) { %srequires *p == 0; ensures result == 0; } by { %s }\n'%(rq+con,proof))
  k('call','return st(p, q);',own,'fold(vw(p)); '+E2,V+st%('consumes vw(p); consumes *q;','unfold(vw(p));'),SC)
  k('call2','return st(p, q);',own,'fold(vw(p)); '+E2,V+st%('consumes *q; consumes vw(p);','unfold(vw(p));'),SC)
  k('callo','return st(p, q);',own,'fold(vw(p)); '+E2,V+st%('owns vw(p); owns *q;','unfold(vw(p));'),SC)
  k('fold2','return st(p, q);',own,'fold(vw(p)); fold(vv(p)); fold(pr(p, q)); '+E2,V2+'resource pr(p: int32*, q: int32*) { owns *q; owns vv(p); }\n'+st%('consumes pr(p, q);','unfold(pr(p, q)); unfold(vv(p)); unfold(vw(p));'),SC)
  k('foldq','return st(p, q);',own,'fold(vw(p)); fold(ce(q)); fold(pr(p, q)); '+E2,V+'resource ce(p: int32*) { owns *p; }\nresource pr(p: int32*, q: int32*) { owns vw(p); owns ce(q); }\n'+st%('consumes pr(p, q);','unfold(pr(p, q)); unfold(vw(p)); unfold(ce(q));'),SC)
  k('callq','return st(p, q);',own,'fold(ce(q)); '+E2,V+'resource ce(p: int32*) { owns *p; }\n'+st%('views *p; consumes ce(q);','unfold(ce(q));'),SC)
  k('foldv','return st(p, q);',own,'fold(ce(q)); fold(pr(p, q)); '+E2,V+'resource ce(p: int32*) { owns *p; }\nresource pr(p: int32*, q: int32*) { views *p; owns ce(q); }\n'+st%('consumes pr(p, q);','unfold(pr(p, q)); unfold(ce(q));'),SC)
  k('straight','*q = 1; return *p;',own,'fold(vw(p)); step(); unfold(vw(p)); have *p == 0 by close(); '+E2,V)
  k('kept','*q = 1; return *p;',own,'fold(vw(p)); fold(pr(p, q)); unfold(pr(p, q)); step(); unfold(vw(p)); have *p == 0 by close(); '+E2,V+'resource pr(p: int32*, q: int32*) { owns vw(p); owns *q; }\n')
  for nm,iv,un in (('loop','owns vw(p); owns *q;',''),('loop2','owns pr(p, q);','')):
    k(nm,'int i = 0; while (i < 1) { *q = 1; i = i + 1; } return *p;',own,'step(); step(); fold(vw(p)); '+('fold(pr(p, q)); ' if nm=='loop2' else '')+'loop { %s invariant 0 <= i and i <= 1; invariant viewable(p[0..1]) implies *p == 0; decreases 1 - i; maintain by { %s step_until(loop(0).back_edge); close(); } } '%(iv,'unfold(pr(p, q));' if nm=='loop2' else '')+'unfold(vw(p)); '+E2,V+'resource pr(p: int32*, q: int32*) { owns vw(p); owns *q; }\n')
  k('fa','return st(p, q);',own,'fold(pr(p, q)); '+E2,'resource pr(p: int32*, q: int32*) { forall (i: int32) requires 0 <= i and i < 1 { views p[i]; } owns *q; }\n'+st%('consumes pr(p, q);','unfold(pr(p, q));'),SC)
