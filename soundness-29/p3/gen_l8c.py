exec(open('/tmp/claude-0/s/559362094638/scratchpad/p3/gen_q3.py').read().split('# ---- 7643')[0])
R='resource cell(p: int32*) { owns *p; }\nresource obj(o: struct s*) { owns o->q; owns *o->q; }\nresource ob2(o: struct s*) { owns o->q; owns o->a; owns *o->q; }\nresource dp(o: struct s*) { owns o->nx; owns o->nx->q; owns *o->nx->q; }\nresource rng(p: int32*, n: int32) { owns p[0..n]; }\nresource rec(p: int32*, n: int32) { if n > 0 { owns *p; owns rec(p + 1, n - 1); } }\nresource maybe(p: int32*, c: int32) { if c != 0 { owns *p; } }\n'
D='struct s { int a; int b; int *q; struct s *nx; };\nint G;\n'
def c(n,decl,specs,params,body,creq,stale,true='1 == 1',proof=None):
    cs=params.replace('int *','int32* ').replace('int ','int32 ').replace('struct s *','struct s* ')
    for k,v in (('F',stale),('T',true)):
        cfd('l8c',k+'_'+n,D+decl+'int f(%s) { %s }\n'%(params or 'void',body),R+specs+'int32 f(%s) { %s ensures %s; }%s\n'%(cs,creq,v,' by { %s }'%proof if proof else ''))
def pair(res,arg,val,decl_t,spec_t,**k):
    return ('void take(%s);\nvoid give(%s);\n'%(decl_t,decl_t),'extern void take(%s) { consumes %s; ensures %s == old(%s); }\nextern void give(%s) { produces %s; }\n'%(spec_t,res,val,val,spec_t,res))
E=' step_until(function.exit); close();'
d,s=pair('cell(o)','','*o','int *o','int32* o'); c('cell',d,s,'int *o','take(o); give(o); return *o;','owns *o; requires *o == 5;','result == 5',proof='fold(cell(o)); step(); step(); unfold(cell(o));'+E)
d,s=pair('rng(o, 2)','','o[1]','int *o','int32* o'); c('rng',d,s,'int *o','take(o); give(o); return o[1];','owns o[0..2]; requires o[1] == 5;','result == 5',proof='fold(rng(o, 2)); step(); step(); unfold(rng(o, 2));'+E)
d,s=pair('maybe(o, 1)','','*o','int *o','int32* o'); c('maybe',d,s,'int *o','take(o); give(o); return *o;','owns *o; requires *o == 5;','result == 5',proof='fold(maybe(o, 1)); step(); step(); unfold(maybe(o, 1));'+E)
d,s=pair('rec(o, 1)','','*o','int *o','int32* o'); c('rec',d,s,'int *o','take(o); give(o); return *o;','owns *o; requires *o == 5;','result == 5',proof='fold(rec(o + 1, 0)); fold(rec(o, 1)); step(); step(); unfold(rec(o, 1));'+E)
for nm,res,own,val,prm in (('obj','obj(o)','owns o->q; owns *o->q;','*o->q','return *o->q;'),('ob2','ob2(o)','owns o->q; owns o->a; owns *o->q;','*o->q','return *o->q;'),('ob2a','ob2(o)','owns o->q; owns o->a; owns *o->q;','o->a','return o->a;'),('dp','dp(o)','owns o->nx; owns o->nx->q; owns *o->nx->q;','*o->nx->q','return *o->nx->q;')):
    d,s=pair(res,'',val,'struct s *o','struct s* o')
    c(nm,d,s,'struct s *o','take(o); give(o); '+prm,own+' requires %s == 5;'%val,'result == 5',proof='fold(%s); step(); step(); unfold(%s);'%(res,res)+E)
    c(nm+'c',d,s,'struct s *o','take(o); give(o); '+prm,'consumes %s; requires %s == 5;'%(res,val),'result == 5',proof='step(); step(); unfold(%s);'%res+E)
    # give also keeps pointer: value may still change
    c(nm+'k',d,s.replace('produces %s; }'%res,'produces %s; ensures o->q == old(o->q); }'%res),'struct s *o','take(o); give(o); '+prm,own+' requires %s == 5;'%val,'result == 5',proof='fold(%s); step(); step(); unfold(%s);'%(res,res)+E)
    # saved pointer
# giving resource built around a cell given away plainly
c('plaintoobj','void take(int *p);\nvoid mk(struct s *o, int *p);\n','extern void take(int32* p) { consumes *p; ensures *p == old(*p); }\nextern void mk(struct s* o, int32* p) { consumes o->q; produces obj(o); ensures o->q == p; }\n','struct s *o, int *p','take(p); mk(o, p); return *p;','owns o->q; owns *p; requires *p == 5;','result == 5',proof='step(); step(); unfold(obj(o));'+E)
c('plaintoobj2','void take(int *p);\nvoid mk(struct s *o, int *p);\n','extern void take(int32* p) { consumes *p; ensures *p == old(*p); }\nextern void mk(struct s* o, int32* p) { consumes o->q; produces obj(o); ensures o->q == p; }\n','struct s *o, int *p','take(p); mk(o, p); return *o->q;','owns o->q; owns *p; requires *p == 5;','result == 5',proof='step(); step(); unfold(obj(o));'+E)
c('loctoobj','void take(int *p);\nvoid mk(struct s *o, int *p);\n','extern void take(int32* p) { consumes *p; ensures *p == old(*p); }\nextern void mk(struct s* o, int32* p) { consumes o->q; produces obj(o); ensures o->q == p; }\n','struct s *o','int x = 5; take(&x); mk(o, &x); return x;','owns o->q;','result == 5',proof='step(); step(); step(); unfold(obj(o));'+E)
c('loctorng','void take(int *p);\nvoid mk(struct s *o, int *p);\n','extern void take(int32* p) { consumes *p; ensures *p == old(*p); }\nextern void mk(struct s* o, int32* p) { owns o->q; produces *o->q; ensures o->q == p; }\n','struct s *o','int x = 5; take(&x); mk(o, &x); return x;','owns o->q;','result == 5')
c('ptorng','void take(int *p);\nvoid mk(struct s *o, int *p);\n','extern void take(int32* p) { consumes *p; ensures *p == old(*p); }\nextern void mk(struct s* o, int32* p) { owns o->q; produces *o->q; ensures o->q == p; }\n','struct s *o, int *p','take(p); mk(o, p); return *p;','owns o->q; owns *p; requires *p == 5;','result == 5')
c('retobj','void take(int *p);\nstruct s *mk(int *p);\n','extern void take(int32* p) { consumes *p; ensures *p == old(*p); }\nextern struct s* mk(int32* p) { produces obj(result); ensures result->q == p; }\n','int *p','take(p); struct s *o = mk(p); return *p;','owns *p; requires *p == 5;','result == 5',proof='step(); step(); unfold(obj(o));'+E)
c('retpp','void take(int *p);\nint **mk(int *p);\n','extern void take(int32* p) { consumes *p; ensures *p == old(*p); }\nextern int32** mk(int32* p) { produces *result; produces **result; ensures *result == p; ensures aligned(result, 8); }\n','int *p','take(p); int **o = mk(p); return *p;','owns *p; requires *p == 5;','result == 5')
sep='requires separate(memory(o[0..1]), memory(p[0..1])); '
tg='void take(int *p);\nvoid give(int *p);\n'; ts='extern void take(int32* p) { consumes *p; ensures *p == old(*p); }\nextern void give(int32* p) { produces *p; }\n'
c('two',tg,ts,'int *o, int *p','take(o); take(p); give(p); give(o); return *o;',sep+'owns *o; owns *p; requires *o == 5;','result == 5')
c('keep',tg,ts,'int *o, int *p','take(p); give(p); return *o;',sep+'owns *o; owns *p; requires *o == 5;','result == 4','result == 5')
c('keepx',tg,ts,'int *o, int *p','take(p); *o = 7; give(p); return *o;',sep+'owns *o; owns *p; requires *o == 5;','result == 5','result == 7')
c('swp',tg+'void swp(int *o, int *p);\n',ts+'extern void swp(int32* o, int32* p) { consumes *o; produces *p; }\n','int *o, int *p','take(p); swp(o, p); give(o); return *p;',sep+'owns *o; owns *p; requires *p == 5;','result == 5')
c('swp2',tg+'void swp(int *o, int *p);\n',ts+'extern void swp(int32* o, int32* p) { consumes *o; produces *p; ensures *p == old(*o); }\n','int *o, int *p','take(p); swp(o, p); give(o); return *p;',sep+'owns *o; owns *p; requires *p == 5; requires *o == 6;','result == 5','result == 6')
c('wrp','void give2(int *p);\n','extern void give2(int32* p) { produces p[0..2]; }\n','int *o','give2(o); o[1] = 3; return 0;','produces o[1..2]; produces o[0..1];','o[1] == 4','o[1] == 3')
c('ctl2',tg,ts,'int *o, int *p','give(o); *o = 3; return 0;','owns *p; produces *o;','*p == old(*p) + 1','*o == 3')
c('undecl',tg,ts,'int *o, int *p','give(o); *o = 3; take(o); return 0;','owns *p; ','1 == 2')
c('undecl2',tg,ts,'int *o, int *p','if (o == p) { take(o); give(o); *p = 3; } return 0;','views *p; ','1 == 2')
c('mem2','void ta(struct s *o);\nvoid ga(struct s *o);\n','extern void ta(struct s* o) { consumes o->a; ensures o->a == old(o->a); }\nextern void ga(struct s* o) { produces *o; }\n','struct s *o','ta(o); ga(o); return o->a;','owns o->a; requires o->a == 5;','result == 5')
